From BusyCoq Require BB62 Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_measured lin3e41_tow lin3e512_turn lin3e659_bound lin3e664_solid lin3f27_fold lin3h05_origin lin3h07_young lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h92_meter.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Definition bump (ws:list lin3f27_fold.rowD) : list lin3f27_fold.rowD :=
 match ws with (d,r,u,mm,v)::ws' => (d,r,u,S mm,v)::ws' | [] => [] end.
Section Root.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*DL+6).
Local Notation rootRow := (@advance true ka (2*DL+5) (@advance true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)))).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka<=17.
Hypothesis Lim : forall Q, Q<=2*DL+5 -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=2*DL+5 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Hypothesis Late : CR<QL.
Definition atRefusalK (FbN:N) (ws:list lin3f27_fold.rowD) (X:list run) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=rowsRuns ((d0,r0,CR,QL,rootRow)::ws) X.
End Root.
