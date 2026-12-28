(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e206_to_e482_bill e237_to_xx0_contact e39_to_w48_pow e40_to_e273_merge.
From L3 Require lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e558_action.
Import lin3e41_tow lin3e525_tick lin3e257_gate lin3e526_scan lin3e526_child lin3e273_merge.
Export lin3e540_visit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Definition fullRow d r rs g gf :=
 scanned d r rs /\ (4100<=g)%N /\ enough d (lastPaid (dP d) r rs) g gf.
Lemma row_charged d r rs g gf :
 fullRow d r rs g gf -> charged d r rs (sixGap (dP d)) g gf.
Proof.
 intros (S0 & H & E). rewrite (proj2 (proj2 S0)) in E.
 destruct E as ((A & B & C) & L & _).
 split;[exact S0|]. split;[exact (conj eq_refl H)|]. split;[|exact L].
 split;[exact A|]. split;[exact B|]. unfold gate. rewrite C. reflexivity.
Qed.
End lin3e558_action.

Module lin3e577_action.
Import lin3e257_gate lin3e558_action lin3e577_tick.
Lemma widen d x g gf : enough d x g gf -> carries d x g gf.
Proof.
 intros ((B & A & W) & C). split;[|exact C].
 split;[exact B|]. split;[exact A|]. unfold lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
End lin3e577_action.

Module lin3e583_call.
Import lin3e257_gate lin3e577_action lin3e582_route lin3e582_tick.
Lemma prior_pay d x g gf : enough d x g gf -> reserved d x g gf.
Proof.
 intro H. destruct (widen d x g gf H) as [B U]. exact (conj (old_route _ _ _ B) U).
Qed.
End lin3e583_call.
