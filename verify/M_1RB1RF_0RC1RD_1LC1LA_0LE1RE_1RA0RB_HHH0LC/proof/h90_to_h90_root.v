(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62.
From L3 Require Import d0_to_e18_cycle e137_to_e293_walk e206_to_e618_low e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e242_to_f44_endv
 e270_to_e615_leaf e318_to_i23_rows e445_to_i49_final e494_to_h10_route e495_to_e498_short e516_to_e581_gate e556_to_i44_tape e83_to_e105_model.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h92_meter.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e137_cnt lin3e223_cycle lin3e308_gate lin3e308_test lin3e368_origin lin3e653_find.
Local Open Scope Z_scope.
Local Opaque pK P0K cntA.
Definition measuredL k q := Yq k 17 4*lam2^Z.of_nat (q+2).
Definition chargeL k q := 160*1021*256*1021*measuredL k q.
Definition turnsOKL k q := chargeL k q <? 2^pK k.
Notation meter_formulaL := (lin3e699_guard.meter_formulaO true).
Notation gates_exactL := (lin3e699_guard.gates_exactO true).
Definition lastTurnL k :=
 let q:=lin3e699_guard.lastTurn k in nextCut q (turnsOKL k q).
End lin3h92_meter.

Module lin3x03_site.
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e20_zone lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Section Site.
Variables (n:nat) (CR:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Lemma date_early : lin3h05_origin.first_dateO true ka<=CR.
Proof.
 pose proof (lin3h70_root.bottom_ageL true ka CR K (conj Lim Over)) as A.
 unfold lin3h15_base.first_date in A. change (@lin3h15_base.irr true) with true in A. clear - A. lia.
Qed.
Lemma free_split R j z (c:Q*tape) T w :
 lin3h07_young.freeAtT n R j z c -> runsZ up z R=runsZ up w T -> lin3h07_young.freeAtT n T j w c.
Proof. intros H E. unfold lin3h07_young.freeAtT,lin3h05_origin.freeAtO,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H. Qed.
End Site.
End lin3x03_site.
