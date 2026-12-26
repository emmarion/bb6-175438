(* lin3xw7_ready (stage lin3xw7): EVERY ROW IS READY AT EVERY DATE IT CAN HAVE: no 2(16k+80).
   floor52 : rU k j + 3 >= 52 * 4^(k-5-j) (the top row is >= 49, and each row is >= 4 * (the row above) + 9).
   row_lean3 : the four lean facts of lin3i43_lean.lean_any (clearOK, paidOK, midOK, leanOK) hold for row j at every date u >= rU k j,
               by lin3xw7_clock.lean_fast with s = 13 * 4^(k-5-j) dates: 8k+64+8(j+1) <= 8 * 2^(j+1) * s because 2^(j+1) * 4^(k-5-j) >= 2^(k-4).
   row_ready3 : lin3xu0_row.row_ready2 without its premise 2(16k+80) <= rU k j (k = z+7, j+5 <= k).
   The premise 2(16k+80) was bookkeeping of the clock (one base-4 digit per date, from 4 | lambda), not a property of the machine. *)
From L3 Require lin3xu0_row lin3xw3_low lin3xw7_clock lin3xe2_row lin3f56_lean lin3f27_link lin3e41_tow lin3e38_lvl lin3e39_inst.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.

Theorem floor52 k z j : k=z+7 -> j+5<=k -> 52*4^(k-5-j)<=rU k j+3.
Proof.
 intros K J. assert (G:forall i,i<=k-5 -> 52*4^i<=rU k (k-5-i)+3).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. pose proof (lin3xw3_low.top_floor k z K). cbn. lia.
   - specialize (IH ltac:(lia)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
     pose proof (lin3xw3_low.date_floor k z (S (k-5-S i)) K ltac:(lia)) as F.
     pose proof (lin3xw3_low.below_room k (k-5-S i) (rU k (S (k-5-S i))) ltac:(lia) (le_n _)). rewrite Nat.pow_succ_r'. lia. }
 replace j with (k-5-(k-5-j)) at 2 by lia. apply G. lia.
Qed.

Lemma lin_pow m : 16*(m+7)+32<=104*2^(m+3).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+3) with (S (m+3)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.

Lemma room k j : 7<=k -> j+5<=k -> 8*k+64+8*S j<=8*2^S j*(13*4^(k-5-j)).
Proof.
 intros K J. assert (E:2^S j*4^(k-5-j)=2^(S j+2*(k-5-j))) by (rewrite Nat.pow_add_r,Nat.pow_mul_r;reflexivity).
 assert (M:2^(k-4)<=2^(S j+2*(k-5-j))) by (apply Nat.pow_le_mono_r;lia).
 pose proof (lin_pow (k-7)) as L. replace (k-7+7) with k in L by lia. replace (k-7+3) with (k-4) in L by lia.
 assert (A:8*2^S j*(13*4^(k-5-j))=104*(2^S j*4^(k-5-j))) by ring. lia.
Qed.

Theorem row_lean3 k z j u : k=z+7 -> j+5<=k -> rU k j<=u ->
 lin3f56_lean.clearOK (rD k j) (rR k j) u /\ lin3f27_link.paidOK (rD k j) (rR k j) u /\ lin3f27_link.midOK (rD k j) (rR k j) u /\ lin3f27_link.leanOK (rD k j) (rR k j) u.
Proof.
 intros K J U. assert (K7:7<=k) by lia. pose proof (floor52 k z j K J) as F. pose proof (lin3xw3_low.date_floor k z j K J) as F49.
 assert (P1:1<=4^(k-5-j)) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));lia).
 exact (lin3xw7_clock.lean_fast (rD k j) (rR k j) k (S j) u (13*4^(k-5-j)) K7 ltac:(lia) (lin3xu0_row.row_size k j K7 ltac:(lia))
   (lin3xu0_row.row_lam k j K7 ltac:(lia)) (lin3xu0_row.row_kap k j K7 ltac:(lia)) (lin3xu0_row.row_plain k j K7 ltac:(lia))
   (lin3xu0_row.row_rapid k j K7 ltac:(lia)) (room k j K7 J) ltac:(lia) ltac:(lia)).
Qed.

Theorem row_clear3 k z j u : k=z+7 -> j+5<=k -> rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J U. exact (proj1 (row_lean3 k z j u K J U)). Qed.

Theorem row_ready3 k z j : k=z+7 -> j+5<=k -> rU k j<rM k j -> lin3xe2_row.ready (rD k j) (rR k j) (rU k j) (S j).
Proof.
 intros K J L. assert (K7:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (lin3xw3_low.date_floor k z j K J) as F49. unfold lin3xe2_row.ready.
 split;[exact (lin3xu0_row.row_reg k j K7 J4)|]. split;[exact (lin3xu0_row.row_plain k j K7 J4)|]. split;[exact (lin3xu0_row.row_money k j K7)|].
 split;[exact (lin3xu0_row.row_lam k j K7 J4)|]. split;[exact (lin3xu0_row.row_rapid k j K7 J4)|]. split;[exact (lin3xu0_row.row_lined k j K7 J4)|].
 split;[exact (lin3xu0_row.row_marked k j K7 J4 L)|]. split;[exact (lin3xu0_row.row_digit k j K7 J4)|].
 split;[lia|]. split;[exact (lin3xu0_row.row_fund k j K7 J4)|exact (row_clear3 k z j (S (rU k j)) K J ltac:(lia))].
Qed.

(* lin3xu0's old bound holds by itself for every row deep enough: 52 * 4^(k-5-j) >= 32k+163 (rows 0 and 1 from k = 8 on) *)
Theorem bound_auto k z j : k=z+7 -> j+5<=k -> 32*k+163<=52*4^(k-5-j) -> 2*(16*k+80)<=rU k j.
Proof. intros K J B. pose proof (floor52 k z j K J). lia. Qed.
