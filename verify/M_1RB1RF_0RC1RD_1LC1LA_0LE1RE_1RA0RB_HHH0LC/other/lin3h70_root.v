From L3 Require lin3e257_measured lin3e259_index lin3e318_three lin3e323_land lin3e38_lvl lin3e502_date lin3e570_row lin3e573_order lin3e663_drift lin3e664_prefix lin3e669_origin lin3e671_law lin3e675_zero lin3e695_base lin3e695_edge lin3e695_turn lin3h15_base lin3h15_e504_band lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h68_root.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e669_origin lin3e671_law lin3e675_zero lin3e695_base lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstTest fitsRow forced lin3e606_gate.LevelInv.
From L3 Require Import lin3e695_edge lin3e570_row lin3e323_land lin3e502_date lin3e38_lvl lin3e318_three lin3h68_root.
Local Open Scope nat_scope.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Opaque lin3h15_e504_hist.due.
Lemma bottom_cashL (b:lin3h15_base.Line) k u :
 6<=k -> rowIn (lowD k 3) (dueL b k 0) u=dueL b k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite (@lin3h15_e504_hist.due_step b) by exact K. rewrite <-IH. reflexivity.
Qed.
Lemma bottom_priceL (b:lin3h15_base.Line) k u j :
 6<=k -> valueAt (lowD k 3) (dueL b k 0) u j= @lin3h15_e504_update.mark b k (S u) j.
Proof.
 intro K. rewrite (@lin3h15_e505_pay.mark_out b) by exact K. unfold lin3h15_e505_pay.exitPay.
 rewrite <-(bottom_cashL b k u K). reflexivity.
Qed.
Lemma bottom_readyL (b:lin3h15_base.Line) k :
 7<=k -> viable (lowD k 3) (dueL b k 0) /\ rapid (lowD k 3).
Proof.
 intro K. destruct (@lin3h15_e504_band.due_band b k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split;[exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo)))|exact (proj2 (bottom_ready k K))].
Qed.
Lemma first_dateL (b:lin3h15_base.Line) k : @lin3h15_base.first_date b k<=S (first_date k).
Proof.
 apply (@lin3h15_base.correct_date b). left.
 pose proof (proj1 (correct_date k (first_date k)) (le_n _)).
 pose proof (@lin3h15_base.origin_range b). lia.
Qed.
Lemma bottom_ageL (b:lin3h15_base.Line) k C :
 7<=k -> firstOverL b k C -> 2* @lin3h15_base.first_date b k<=C.
Proof.
 intros K F. pose proof (root_uniqueL b k _ _ ltac:(lia) F (root_dateL b k K)) as E.
 pose proof (proj1 (date_window b k K)) as W.
 pose proof (bottom_age k _ K (root_date k K)). pose proof (first_dateL b k). lia.
Qed.
Lemma root_marksL (b:lin3h15_base.Line) k C :
 7<=k -> firstOverL b k C -> markedFrom (lowD k 3) (dueL b k 0) C.
Proof.
 intros K F Q j L J. pose proof (bottom_ageL b k C K F). pose proof (Nat.Div0.mul_div_le C 2).
 rewrite bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class b k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Local Transparent fitsRow.
Theorem root_onceL (b:lin3h15_base.Line) k C q :
 let d:=lowD k 3 in let r:=dueL b k 0 in
 7<=k -> firstOverL b k C -> rootFirstL b k C ->
 fitsRow d r C (markerAt 2 C) /\ turnWindow d r 0 C (S (S C+q)).
Proof.
 intros d r K F T. destruct (bottom_readyL b k K) as [V A]. fold d in V,A. fold r in V.
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 split;[exact (proj1 B)|]. intros v J _.
 exact (automatic_turns d r 0 C V eq_refl (root_lined k K) (root_marksL b k C K F)
    (proj2 B) v (proj1 J)).
Qed.
