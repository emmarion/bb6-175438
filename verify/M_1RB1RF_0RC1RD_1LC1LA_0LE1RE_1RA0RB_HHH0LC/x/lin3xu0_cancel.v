(* lin3xu0_cancel (stage lin3xu0): rows are prefixes.  Every run list built by rows is (something not depending on the tail) ++ tail, so equal lists have equal tails.
   Used for the arrival of a row three unpaid at 0 mod 4 (lin3f49_tail gives the entry's tail only up to an equality THROUGH the rows). *)
From L3 Require lin3e672_lean lin3e108_l1 lin3e12_ret lin3e17_ret lin3e20_zone lin3e716_rear lin3e716_iter lin3e766_roll lin3e768_resume lin3e768_both lin3e729_slots lin3f27_link lin3f27_fold lin3e221_loop.
From Coq Require Import List Arith ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e716_rear lin3e716_iter lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Definition pre (f:list run -> list run) : Prop := exists h,forall T,f T=h++T.
Lemma pre_id : pre (fun T=>T). Proof. exists (@nil run). reflexivity. Qed.
Lemma pre_comp f g : pre f -> pre g -> pre (fun T=>f (g T)).
Proof. intros (a & A) (b & B). exists (a++b). intro T. rewrite A,B,app_assoc. reflexivity. Qed.
Lemma pre_inj f T T' : pre f -> f T=f T' -> T=T'.
Proof. intros (h & H) E. rewrite !H in E. exact (app_inv_head _ _ _ E). Qed.
Lemma pre_cons a f : pre f -> pre (fun T=>a::f T).
Proof. intros (h & H). exists (a::h). intro T. rewrite H. reflexivity. Qed.
Lemma pre_app l f : pre f -> pre (fun T=>l++f T).
Proof. intros (h & H). exists (l++h). intro T. rewrite H,app_assoc. reflexivity. Qed.
Lemma pre_trail Gs : pre (trailRuns Gs).
Proof. induction Gs as [|G Gs IH];[exact pre_id|]. exact (pre_cons _ _ (pre_cons _ _ IH)). Qed.
Lemma pre_tr Hs : pre (lin3e12_ret.trRuns Hs).
Proof. induction Hs as [|H Hs IH];[exact pre_id|]. exact (pre_cons _ _ (pre_cons _ _ IH)). Qed.
Lemma pre_A P o : pre (runsA P o).
Proof. destruct o as [g|];[|exact pre_id]. exact (pre_comp _ _ (pre_tr _) (pre_app _ _ pre_id)). Qed.
Lemma pre_B P o : pre (runsB P o).
Proof. destruct o as [g|];[|exact pre_id]. exact (pre_app _ _ (pre_cons _ _ pre_id)). Qed.
Lemma pre_Z z : forall P,pre (runsZ P z).
Proof. induction z as [|[[Gs a] b] z IH];intro P;[exact pre_id|]. exact (pre_comp _ _ (pre_trail _) (pre_comp _ _ (pre_A _ _) (pre_comp _ _ (pre_B _ _) (IH _)))). Qed.
Lemma pre_rem d r u m j : pre (remainderAt d r u m j). Proof. exact (pre_trail _). Qed.
Lemma pre_lean d r u h K : pre (behindLean d r u h K).
Proof. exact (pre_comp _ _ (pre_trail _) (pre_comp _ _ (pre_tr _) (pre_app _ _ pre_id))). Qed.
Lemma pre_put d r u m : pre (putRear d r u m).
Proof.
 unfold putRear. cbv zeta. destruct (Z.leb _ _).
 - exact (pre_comp _ _ (pre_trail _) (pre_comp _ _ (pre_A _ _) (pre_rem _ _ _ _ _))).
 - exact (pre_comp _ _ (pre_trail _) (pre_comp _ _ (pre_lean _ _ _ _ _) (pre_rem _ _ _ _ _))).
Qed.
Lemma pre_after d r u m t : pre (rearAfter d r u m t).
Proof. induction t as [|t IH];[exact pre_id|]. exact (pre_comp _ _ (pre_put _ _ _ _) IH). Qed.
Lemma pre_passes d r u h m : pre (lin3e766_roll.afterPasses d r u h m).
Proof. exact (pre_comp _ _ (pre_trail _) (pre_after _ _ _ _ _)). Qed.
Lemma pre_slot P v : pre (lin3e729_slots.slotRuns P v).
Proof. destruct v as [[[n G] a] b]. exact (pre_comp _ _ (pre_trail _) (pre_comp _ _ (pre_A _ _) (pre_B _ _))). Qed.
Lemma pre_row d r u m v : pre (lin3f27_link.rowRuns d r u m v).
Proof. exact (pre_comp _ _ (pre_passes _ _ _ _ _) (pre_slot _ _)). Qed.
Theorem pre_rows ws : pre (lin3f27_fold.rowsRuns ws).
Proof. induction ws as [|[[[[d r] u] m] v] ws IH];[exact pre_id|]. exact (pre_comp _ _ (pre_row _ _ _ _ _) IH). Qed.
Theorem pre_both k : pre (lin3e768_both.bothThird k).
Proof. exact (pre_comp _ _ (pre_passes _ _ _ _ _) (pre_Z _ _)). Qed.
