/* Optional offline reader checks. Run with Node and jsdom 26.x. */
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {JSDOM,VirtualConsole}=require('jsdom');
const errors=[],vc=new VirtualConsole();
vc.on('jsdomError',e=>{errors.push(e);console.error(e.message)});
const src=fs.readFileSync(path.resolve(__dirname,'../../engineering-team-report.html'),'utf8');
const dom=new JSDOM(src,{
  virtualConsole:vc,pretendToBeVisual:true,runScripts:'dangerously',
  url:'file:///reader.html',
  beforeParse(w){w.scrollTo=()=>{}; w.HTMLElement.prototype.scrollIntoView=()=>{}}
});
const w=dom.window,doc=w.document;
const data=JSON.parse(doc.getElementById('data').textContent);
const navigate=url=>{w.location.hash=url;w.route()};
assert.match(doc.querySelector('h1').textContent,/cognitive architecture/);
assert.ok(doc.querySelectorAll('math').length>100);
assert.equal(doc.querySelectorAll('aside script').length,0);
const links=new Set();
for(const [chapter,page] of Object.entries(data.pages)){
 const anchors=Array.from(page.html.matchAll(/href="#([^"]+)"/g),m=>m[1]);
 for(const a of anchors){
    const [file,id]=a.split('@');
    assert(file in data.pages||file in data.sources||file in data.examples,a);
    if(id)assert(+id.substring(1)<=data.sources[file].split('\n').length);
    links.add(a)
 }
 assert(!page.html.includes('MATHFORMULA'));
 assert(!page.html.includes('katex-error'));
 if(chapter!=='docs/Proofs.md'){
   navigate(chapter);
   assert(doc.querySelector('h1'),chapter);
   assert.equal(doc.querySelectorAll('article h2').length,page.headings.filter(x=>x[0]===2).length);
 }
}
for(const [name,p,n] of data.proofs){
  const line=data.sources[p].split('\n')[+n-1];
  assert(line.includes(name.split('.').pop()),name+' '+line);
}
const query=doc.getElementById('q');
query.value='Architecture.deployed';w.search();
const a=doc.querySelector('#hits a');assert(a);navigate(a.hash.slice(1));
assert.match(doc.querySelector('.code .focus').textContent,/theorem deployed/);
w.reset();
for(const url of ['examples','sources','experiment','examples/design.json','docs/Proofs.md','REPORT.md@h3']){
  navigate(url);assert(doc.querySelector('h1'));
  if(url==='examples')assert.equal(doc.querySelectorAll('.unitlist a').length,Object.keys(data.examples).length);
  if(url==='experiment')assert(doc.querySelector('iframe').srcdoc.includes('no failure')||doc.querySelector('iframe').srcdoc.includes('No failure'));
  if(url.endsWith('.json'))assert(doc.querySelectorAll('pre').length===2);
  if(url==='docs/Proofs.md')assert.equal(doc.querySelectorAll('article a[href*="@L"]').length,data.proofs.length);
}
const example=new JSDOM(data.experiment,{virtualConsole:vc,runScripts:'dangerously'});
const el=example.window.document;
for(const [mode,arr] of [['only',[5,9,15]],['live',[10,15,21]]]){
  el.querySelector('[data-mode="'+mode+'"]').click();
  assert.deepEqual(Array.from(el.querySelectorAll('#bars strong'),s=>+s.textContent),arr);
  for(const k of ['clean','tagged','silent']){
    el.querySelector('[data-key="'+k+'"]').click();
    assert.equal(el.querySelector('[data-key][aria-pressed=true]').dataset.key,k);
    assert(el.getElementById('facts').textContent.includes(mode==='only'?'1 bit':'2 bits'));
  }
}
assert.equal(errors.length,0);
console.log('Offline reader passed. '+data.order.length+' pages, '+data.proofs.length+' theorem links, '+links.size+' distinct chapter targets, example navigation, named search and six chart settings.');
w.close();example.window.close();

