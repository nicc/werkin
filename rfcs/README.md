# RFCs

An RFC holds one discussion that needs its own scope while it is unsettled. It keeps that discussion out of the notes until there is something to put in them. The convention is the one from the sibling projects, cut down for a repo with no code.

- **Draft**: being written. **Discussion**: ready for review. **Accepted**: with a pointer to where the outcome now lives. **Rejected** or **Superseded**: kept, with a line on why.
- An accepted RFC changes the notes in the same step: a claim in [notes/model.md](../notes/model.md), entries in [notes/practices.md](../notes/practices.md), terms in [GLOSSARY.md](../GLOSSARY.md). What goes into the notes is written in their own plain words. It is not copied from the RFC. After that the notes are current and the RFC is the record of how they got there. It is not kept in sync.
- Unlike the notes, an RFC may be rough and may hold positions that conflict. Like the notes, it names no authors.
- An RFC is also where an exact or formal account lives. It may go further than the notes and hold results that nothing in them uses.
- Words coined inside an RFC stay inside it until accepted.
- One concern per RFC. File name `rfc_NNN_short_slug.md`.

## How the RFCs relate to the model

The RFCs are the wider material the model is drawn from. The model is not a summary of them and does not depend on them. It is written to be read alone. The RFCs are listed in the [README](../README.md), with a line on what each is behind.

Formal work in an RFC is a check on the model. It can show that a sentence in the model is wrong, that it holds, or where it stops holding. It can also turn up an idea the model lacks. That idea goes into the model only when the project's owner takes it up in review, and then in the model's own words.

## What this did for the model

Every RFC ends with a section of this name. It has one line for each idea, practice or term the RFC touched, and each line starts with one of five words.

- **Introduced.** The idea came from here.
- **Corrected.** A sentence in the notes was wrong and was changed.
- **Confirmed.** The sentence was checked and stood.
- **Limited.** The notes now say where the idea stops.
- **Not used.** Explored here, and nothing in the notes rests on it.

While an RFC is in Discussion, the lines say what it would do. The section is short. It is how a reader of the model finds out how far an idea was tested without reading the test.
