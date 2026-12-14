"""Build the optional four-page printable field guide with ReportLab 4.
Set GUIDE_FONT_DIR to a directory containing the Liberation TTF family.
No third-party fonts are distributed as source files.
"""
from pathlib import Path
import os
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT=Path(__file__).resolve().parents[1]
out=ROOT.parent/"engineering-team-field-guide.pdf"
F=Path(os.environ.get("GUIDE_FONT_DIR","/usr/share/fonts/truetype/liberation"))
for k,f in [('sans','Sans-Regular'),('bold','Sans-Bold'),('serif','Serif-Regular'),
            ('ital','Serif-Italic'),('mono','Mono-Regular')]:
    pdfmetrics.registerFont(TTFont(k,str(F/('Liberation'+f+'.ttf'))))
W,H=612,792
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1)
c.setTitle("What a team needs to know")
c.setAuthor("Engineering research · Lean companion")
c.setSubject("Four-page field guide for designing decisions, artifacts and handoffs")
ink="#183435";text="#253f41";dim="#506967";teal="#006b60";light="#e7f2ee";line="#cedbd6"
gold="#ac6727";orange="#d99b48";almond="#fcf2dd";paper="#fffefa";white="#ffffff"

def rect(x,y,w,h,fill,rad=0):
    c.setFillColor(col(fill)); c.roundRect(x,H-y-h,w,h,rad,fill=1,stroke=0)
def rule(y,x=44,end=568,fg=line,lw=.7):
    c.setStrokeColor(col(fg));c.setLineWidth(lw);c.line(x,H-y,end,H-y)
def put(x,y,s,f="sans",size=11,fg=text,side="left",limit=None):
    s=str(s)
    width=pdfmetrics.stringWidth(s,f,size)
    left=x if side=="left" else x-width/2 if side=="middle" else x-width
    if not (0<=left and left+width<W and y<H and (limit is None or width<=limit+0.01)):
        raise ValueError((s,width,x,y,limit))
    c.setFillColor(col(fg));c.setFont(f,size)
    c.drawString(left,H-y,s)
def para(x,y,s,w,f="sans",size=11.5,lead=15.8,fg=text,bottom=None):
    current=""
    for word in s.split():
        test=(current+" "+word).strip()
        if current and pdfmetrics.stringWidth(test,f,size)>w:
            put(x,y,current,f,size,fg,limit=w);y+=lead;current=word
        else:current=test
    if current:put(x,y,current,f,size,fg,limit=w)
    if bottom and y>bottom:raise ValueError((current,y,bottom))
    return y
def cap(x,y,s,fg=teal):
    put(x,y,s.upper(),"bold",9.3,fg)
def start(n,title,section):
    c.bookmarkPage("page"+str(n));c.addOutlineEntry(title,"page"+str(n))
    rect(0,0,W,H,paper)
    rect(44,31,8,8,teal);rect(55,31,8,8,orange)
    cap(73,39,"Engineering decisions   /   Field guide")
    put(568,39,section.upper(),"bold",9.3,dim,"right")
    rule(54)
    rule(744);put(44,761,"Research companion   /   Lean 4.19.0   /   December 2026","sans",9,dim)
    put(568,761,f"0{n}    /    04","mono",9,teal,"right")
def small(x,y,s,f="sans",size=9.3,fg=dim):
    put(x,y,s,f,size,fg)
def title(y,s,size=33):
    put(44,y,s,"serif",size,ink,limit=524)
def draw_table(x,y,widths,rows,h=27,hi=None):
    w=sum(widths)
    for i,row in enumerate(rows):
        top=y+i*h
        if i==0:rect(x,top,w,h,light)
        if i==hi:rect(x,top,w,h,almond)
        for j,(cell,cw) in enumerate(zip(row,widths,strict=True)):
            left=x+sum(widths[:j])
            put(left+9 if not j else left+cw/2,top+.635*h,cell,
                'bold' if i==0 or j==0 else 'sans',10.2,teal if i==0 else ink,
                'left' if not j else 'middle',cw-12)
        rule(top+h,x,x+w)

start(1,"What a team needs to know","01   /   The method")
title(106,"What a team needs to know",38)
para(44,141,"Can we derive a team’s decisions, shared artifacts and memory from the work? Yes, when we also specify who can observe what, by when, at what cost, and with which permission to act.",516,"serif",16.5,21.2,ink,189)
rect(44,213,524,100,light,10)
cap(61,235,"Begin with a counterexample")
para(61,259,"Find two histories the next reader could confuse. Write the actions each history permits. If no action is safe in both, who can tell the difference in time?",482,"serif",15.4,19,ink,302)
cap(44,346,"Four design questions")
for i,(k,s) in enumerate([
    ("Who decides?","Name the owner of the promise. Separate a product judgment from the observations that tell us whether the promise was kept."),
    ("What must cross?","Name the possible worlds, private evidence and public messages. Give the decision maker only a signal someone can actually produce."),
    ("What survives?","Try a restart, handoff or policy change. Ask for the shortest future event sequence that makes two equivalent-looking histories diverge."),
    ("How could we be wrong?","Trace expected and actual evidence back to their sources. Test the proposed design against a shared mistake and an unavailable reader.")]):
    y=374+i*58
    put(44,y,str(i+1).zfill(2),"mono",10,teal)
    put(73,y,k,"bold",12,ink,limit=162)
    para(235,y,s,331,size=11.1,lead=14.5,bottom=y+32)
    rule(y+41)
cap(44,622,"What a solver can return")
para(44,648,"A policy, an installed set of readings, independent instructions, a memory table, a minimum cost, or evidence that the proposed team cannot work. Each result is conditional on the model supplied.",511,"serif",14.7,18.5,ink,693)
small(44,718,"Read sections 1–4 and 16 of REPORT.md. The last page is a reusable decision worksheet.")
c.showPage()

start(2,"A recovery promise","02   /   Product")
title(99,"What did the tap promise?")
para(44,132,"A user marks a phrase. The mark can be absent, staged, or durable. Two readers must show the same indication. A staged write can still finish or be interrupted. The owner allows either indication while staged.",520,"serif",15,18.5,ink,175)
cap(44,205,"A positive indication needs one bit. Maintaining it needs two.")
draw_table(44,219,[118,142,132,132],[
    ("State","Allowed now","After finish","After interruption"),
    ("Durable","Positive","Durable","Durable"),
    ("Staged","Either","Durable","Absent"),
    ("Absent","Negative","Absent","Absent")],26,2)
para(44,348,"Finish separates staged from absent. Interruption separates it from durable. Three distinct internal states are necessary, even if the person sees only two possible indications.",516,size=11.5,lead=15,bottom=383)
cap(44,408,"Minimum cost for the same decision after every event")
rect(44,425,10,10,teal,1);small(60,434,"Shared setup")
rect(148,425,10,10,orange,1);small(164,434,"Memory provision")
for i,(s,n) in enumerate([("Clean handoff",4),("One named fault",9),("One silent fault",15)]):
    y=451+31*i
    put(44,y+13,s,"bold",10.6,ink)
    rect(173,y,336,17,"#f0f2ee",1)
    rect(173,y,n*16,17,teal,1);rect(173+n*16,y,96,17,orange,1)
    put(534,y+13,n+6,"bold",12,ink)
para(44,554,"Synthetic fees. One extra bit across both readers costs three units. Fault identification is assumed reliable and free when available. Costs are illustrative.",512,size=10,lead=13,fg=dim,bottom=571)
rect(44,596,524,96,light,8);cap(61,618,"The first product experiment")
para(61,639,"Show the owner two crash replays. Separate touch feedback, acceptance, durable metadata and actual playback. Ask which experience breaks the promise. Have an agent keep the full trace and independently replay the answer.",484,size=11.3,lead=15,bottom=680)
small(44,718,"Model only. No shipping behavior is asserted. See docs/Architecture.md and examples/design.json.")
c.showPage()

start(3,"A release decision","03   /   Infrastructure")
title(99,"What did the dashboard omit?")
para(44,131,"Three services each raise a Boolean flag. Two flags on the same request count as a miss. Every pairwise table agrees between these populations. A majority of the requests passes in one and fails in the other.",520,"serif",15,18.5,ink,179)
cap(44,205,"Each row represents 2,500 requests")
for j,(label,patterns,n) in enumerate([("Population A",["000","011","101","110"],7500),("Population B",["001","010","100","111"],2500)]):
    x=44+272*j
    rect(x,220,252,163,light,8);put(x+14,242,label,"bold",11,ink)
    for i,p in enumerate(patterns):
        y=254+i*22
        for k,d in enumerate(p):
            rect(x+14+k*27,y,22,17,teal if d=="1" else white,2)
            put(x+25+k*27,y+12,d,"mono",10,white if d=="1" else dim,"middle")
        put(x+111,y+12,"Miss" if p.count("1")>=2 else "Pass","bold",10,gold if p.count("1")>=2 else teal)
    put(x+14,367,f"{n:,} misses out of 10,000","bold",12,ink)
para(44,407,"Check any pair of columns. Each two-bit pattern appears once on either side. A single additional joint count, such as 000, settles the entire table under these binary assumptions. The producer must actually observe that combination.",517,size=11.4,lead=15,bottom=447)
cap(44,478,"Before replacing a rolling monitor")
para(44,499,"From a minimal monitor for the eleventh miss in 10,000 requests, how much historical evidence is needed to change the rule?",516,size=11.4,lead=15,bottom=518)
draw_table(44,531,[185,96,104,139],[
    ("New rule","Fresh bits","Handoff bits","Wait if no handoff"),
    ("Tenth miss","112","4","10 events"),
    ("All cutoffs 1 to 11","121","10","10 events"),
    ("Twelfth miss","131","14","9,989 events")],25,2)
para(44,655,"The old code uses 121 bits. The same width can encode eleven thresholds from a fresh start, yet it cannot restore the distinctions already forgotten. A handoff assumes someone still has the old window.",518,size=11.4,lead=15,bottom=692)
small(44,718,"See docs/Overlap.md and docs/Migration.md for constructions, limits and recovery algorithms.")
c.showPage()

start(4,"Decision worksheet","04   /   Worksheet")
title(98,"One decision to redesign")
para(44,128,"Use one copy per promise. Each shaded area is an editable field. Use case IDs or synthetic examples for sensitive work.",519,"serif",14,17.5,ink,150)
questions=[
 ("Decision and owner","What action can be taken? Who determines which outcomes are acceptable?"),
 ("The closest disagreement","Which history requires the action? Which most similar history forbids it?"),
 ("Readers and authority","What can each reader actually tell apart before acting? Who needs the same answer?"),
 ("Future events","Which restart, change or handoff would expose a distinction we currently discard?"),
 ("Shared failures","Which observations could all be wrong together? What would still be trustworthy?"),
 ("Costs and deadlines","Which limits are hard? What do we want to minimize among feasible alternatives?"),
 ("Test and stopping rule","Which held-out case could refute the plan? What result would change the decision?")]
for j,(name,question) in enumerate(questions):
    y=173+j*77
    put(44,y,name,"bold",11.5,teal)
    put(44,y+15,question,"sans",10.65,text,limit=520)
    c.acroForm.textfield(name=f"decision_{j+1}",tooltip=name,x=44,y=H-y-60,width=524,height=38,
       fontName="Helvetica",fontSize=10,textColor=col(ink),borderColor=col(line),
       fillColor=col("#f2f7f3"),borderWidth=.7,borderStyle="solid",fieldFlags="multiline",
       maxlen=245,forceBorder=True)
small(44,723,"After the trial, keep the counterexample, version the promise and name the next review trigger.")
c.showPage()
c.save()
print(out)

