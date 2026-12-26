From L3 Require lin3xu0_cancel lin3e766_roll lin3e766_turn lin3e766_place lin3e766_lean lin3e766_view lin3e766_base lin3e766_rows lin3e767_back lin3e767_four lin3e767_paid lin3e767_resume lin3e767_rows lin3e768_choose lin3e768_both lin3e108_l1 lin3e20_zone lin3e584_row.
From Coq Require Import List Arith ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
(* lin3xu8_pre (stage lin3xu8, ROWGEN): the entry's saved tail through the OLD rows (lin3e767_back.aboveRuns, lin3e768_choose.rear) is a prefix of the tail, WHATEVER the rows' tests.
   lin3xu0_cancel had it only for the rows that pass (rowsRuns); a spent row four or later makes aboveRuns a row list the machine does not follow, but it is still a prefix,
   so the entry's two witnesses w, w' (lin3f49_tail.savedV) give the same tail: same_tail8.  No level condition. *)
Local Notation pre := lin3xu0_cancel.pre.
Lemma pre_spare d x G : pre (lin3e766_turn.spareRear d x G).
Proof.
 unfold lin3e766_turn.spareRear. cbv zeta. destruct (Z.leb _ _).
 - unfold lin3e766_place.crossedRear. exact (lin3xu0_cancel.pre_Z _ _).
 - unfold lin3e766_lean.slotChild,lin3e108_l1.leanRuns. cbv zeta.
   exact (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_trail _) (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_trail _) (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_tr _) (lin3xu0_cancel.pre_app _ _ lin3xu0_cancel.pre_id)))).
Qed.
Lemma pre_ret d r u m v : pre (lin3e766_roll.returnedRuns d r u m v).
Proof.
 unfold lin3e766_roll.returnedRuns. cbv zeta. destruct v as [[[a G] o] b].
 destruct (andb _ _).
 - exact (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_passes _ _ _ _ _) (lin3xu0_cancel.pre_comp _ _ (pre_spare _ _ _) (lin3xu0_cancel.pre_B _ _))).
 - exact (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_passes _ _ _ _ _) (lin3xu0_cancel.pre_slot _ _)).
Qed.
Lemma pre_retry d r u m : pre (lin3e766_view.retryRow d r u m).
Proof. exact (pre_ret _ _ _ _ _). Qed.
Lemma pre_above k z : pre (lin3e767_back.aboveRuns k z).
Proof.
 induction z as [|i IH].
 - exact (lin3xu0_cancel.pre_comp _ _ (pre_retry _ _ _ _) (lin3xu0_cancel.pre_Z _ _)).
 - exact (lin3xu0_cancel.pre_comp _ _ IH (pre_retry _ _ _ _)).
Qed.
Lemma pre_rear k : pre (lin3e768_choose.rear k).
Proof.
 unfold lin3e768_choose.rear. destruct (lin3e768_choose.extra k);[destruct (lin3e768_choose.needsCarry k)|].
 - exact (lin3xu0_cancel.pre_both k).
 - exact (lin3xu0_cancel.pre_comp _ _ (lin3xu0_cancel.pre_passes _ _ _ _ _) (lin3xu0_cancel.pre_Z _ _)).
 - exact (pre_retry _ _ _ _).
Qed.
Theorem same_tail8 k z w w' (R:list run) :
 lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w R)=lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w' R) ->
 runsZ (dP (lin3e584_row.profile k (S z))) w R=runsZ (dP (lin3e584_row.profile k (S z))) w' R.
Proof.
 intro E. pose proof (lin3xu0_cancel.pre_inj _ _ _ (pre_rear k) E) as E1. unfold lin3e767_rows.aboveSaved in E1.
 pose proof (lin3xu0_cancel.pre_inj _ _ _ (pre_above k z) E1) as E2. unfold lin3e766_rows.shiftRuns in E2. cbv zeta in E2.
 rewrite Nat.add_0_r in E2. exact E2.
Qed.
