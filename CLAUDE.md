# werkin

A knowledge base of Nic's ideas about agentic engineering and engineering practice in general. Nic talks through ideas from several angles; Claude synthesises them into one coherent model and maintains the notes. There is no code.

It has two intended outputs, both derived from the knowledge held here ([notes/outputs.md](notes/outputs.md)). The first is not built. The second exists in a first form as [notes/practices.md](notes/practices.md). The knowledge is the source; the notes are its current implementation.

1. **Starting a new project.** A discussion in which an agent draws practices from here as they are needed. Not a generator, a menu or a questionnaire.
2. **A repository of practices.** Each practice kept in its canonical form. Output 1 draws from it, through the model. It is also where Nic revises practices after projects have used them, and where the practices and ideas are explored, mainly in dialogue with Claude and possibly later as something visual.

## Where things are

| For | Read |
|---|---|
| The front page for a person: what the repo is for, a short synthesis of the model, and where things are | [README.md](README.md) |
| The model: an intent and a set of ideas, and nothing else | [notes/model.md](notes/model.md) |
| What each reference says, how it was read, and where the model departs from it | [notes/prior-art.md](notes/prior-art.md) |
| The repository of practices: from Nic's other projects, each a rule or a candidate, with sources | [notes/practices.md](notes/practices.md) |
| The wider material the model is drawn from: discussions not settled yet, exact accounts, formal checks | [rfcs/](rfcs/README.md) |
| What the two outputs are meant to be like, and what follows | [notes/outputs.md](notes/outputs.md) |
| Terms | [GLOSSARY.md](GLOSSARY.md) |
| Unedited source material | [sources/](sources/) |
| Open threads and what is next | `bd ready` |

## Ground rules

- **The notes are a synthesis, not a log.** When the conversation changes something, rewrite the affected text in place so each note reads as one current statement. Git keeps the history. Don't append dated entries.
- **A note reads standalone.** Write for a person who was not in the conversation. State the claim; don't answer an earlier version of it, and don't say what a word used to be or who corrected what. The model in particular opens with its intent and unpacks in order. The ideas sit in four groups. Each idea opens with one short sentence that can be held in the head. The intent lists those sentences word for word, group by group and in the same order, and no idea is without one. Its units are called ideas. The README's synthesis is a reading of the model: when the intent or its list of ideas changes, the synthesis is rewritten in the same pull request.
- **Review happens in pull requests, not in the text.** The notes carry no *agreed* or *proposed* marks. Put a change on a branch, open a pull request, and say in its description what is new and what is your own inference. What is on `main` has been through that. Agreement with a summary is not agreement with every word in it, so point Nic at the specific sentences that need his view.
- **The notes and RFCs have no named authors.** They are written as co-authored: no "Nic said", no dated attributions, no names of the people whose ideas are in them. Where a role is needed, say "the person" or "the project's owner". Public projects can be named. A private project is described without its name or its owner. `sources/` is the exception: it keeps material as received.
- **Use the glossary.** A new term goes into it in the same pull request that first relies on it. The central words are *artifact*, *computation*, *meaning* and *reading*. A jig is one example of a reading; don't use the word for readings in general, and don't build the model around it.
- **Sources are not edited.** `sources/` holds transcripts and other starting material as received. The one exception is a third party's material: file paths, message times and the names of projects that are not public are removed before it is kept, and the file says so. Nic's own prose anywhere is left alone unless he asks for a change.
- **Sibling projects are read-only.** The practices come from `../generative-morphology`, `../synesthetica`, `../mcnoose-dot-com` and `../mpc-stumbler`. Read them; change nothing there.
- **No structure ahead of content.** Plain Markdown with slug headings and links. No schema, graph or tooling until a shape repeats and a use asks for it.
- **Open questions go in bd**, not in TODO lists or a questions file. Notes cite the issue id.
- **A discussion that needs its own scope gets an RFC.** It stays in `rfcs/` until Nic accepts it, and only then changes the notes. Don't spread an unsettled discussion across the other files.
- **No spherical cows in a vacuum.** An idea earns its place in the model or the practices only when it changes what someone does. True and interesting is not enough. Prior art follows from it: it holds the references the model relies on, not everything that was read. A reference only an RFC uses goes in that RFC's own list.
- **The model is crafted, and the RFCs support it.** The RFCs are the wider material the model is drawn from: explorations, exact accounts and formal checks. They may go further than the model and hold things it never uses. The model is not built out of them. An idea moves from an RFC into the model only through Nic's review, which stands in for use, and it is written in the model's own plain words, not carried over. The model can be read without the RFCs. Each RFC ends by saying what it did for the model ([rfcs/README.md](rfcs/README.md)).
- **Plain register.** No hype. Say what a thing is.
- **Comprehensible before brief.** There is no word budget. Density is good; terseness that makes a reader stop is not. Prefer the plain phrase ("while it is being found", not "meanwhile"). Say how each sentence follows from the one before, and check that a "so" really follows. Use examples anyone would recognise, not ones that need a particular project explained. Where a question is answered with examples, say that they are examples.
- **Commit after each round of Nic's feedback has been applied.** The notes are rewritten in place, so this is the only history. The remote is `github.com/nicc/werkin` and it is public. Anything beyond a small fix goes on a branch with a pull request; don't push to `main` unasked. Nothing from a third party's private work goes in by name.

<!-- BEGIN BEADS INTEGRATION v:1 profile:minimal hash:1105d646 -->
## Beads Issue Tracker

This project uses **bd (beads)** for issue tracking. Run `bd prime` to see full workflow context and commands.

### Quick Reference

```bash
bd ready              # Find available work
bd show <id>          # View issue details
bd update <id> --claim  # Claim work
bd close <id>         # Complete work
```

### Rules

- Use `bd` for ALL task tracking — do NOT use TodoWrite, TaskCreate, or markdown TODO lists
- Run `bd prime` for detailed command reference and session close protocol
- Use `bd remember` for persistent knowledge — do NOT use MEMORY.md files

**Architecture in one line:** issues live in a local Dolt DB; sync uses `refs/dolt/data` on your git remote; `.beads/issues.jsonl` is a passive export. See https://github.com/gastownhall/beads/blob/main/docs/core-concepts/sync-concepts.md for details and anti-patterns.

## Agent Context Profiles

The managed Beads block is task-tracking guidance, not permission to override repository, user, or orchestrator instructions.

- **Conservative (default)**: Use `bd` for task tracking. Do not run git commits, git pushes, or Dolt remote sync unless explicitly asked. At handoff, report changed files, validation, and suggested next commands.
- **Minimal**: Keep tool instruction files as pointers to `bd prime`; use the same conservative git policy unless active instructions say otherwise.
- **Team-maintainer**: Only when the repository explicitly opts in, agents may close beads, run quality gates, commit, and push as part of session close. A current "do not commit" or "do not push" instruction still wins.

## Session Completion

This protocol applies when ending a Beads implementation workflow. It is subordinate to explicit user, repository, and orchestrator instructions.

1. **File issues for remaining work** - Create beads for anything that needs follow-up
2. **Run quality gates** (if code changed) - Tests, linters, builds
3. **Update issue status** - Close finished work, update in-progress items
4. **Handle git/sync by active profile**:
   ```bash
   # Conservative/minimal/default: report status and proposed commands; wait for approval.
   git status

   # Team-maintainer opt-in only, unless current instructions forbid it:
   git pull --rebase
   git push
   git status
   ```
5. **Hand off** - Summarize changes, validation, issue status, and any blocked sync/commit/push step

**Critical rules:**
- Explicit user or orchestrator instructions override this Beads block.
- Do not commit or push without clear authority from the active profile or the current user request.
- If a required sync or push is blocked, stop and report the exact command and error.
<!-- END BEADS INTEGRATION -->
