(* lin3ya2_lean (stage lin3ya2, branch capfree): THE LEAN FACTS OF A ROW WITHOUT 2(16k+80) <= date, for every index j+4 <= k that lin3xu0_row's theorems allow.
   lin3xw7_ready.row_lean3 / row_ready3 are for the real rows j+5 <= k.  The index j = k-4 is not a row of the machine, but the row theorems (lin3xu0_walk, lin3xu0_state, lin3xv6_link) are stated for it;
   there four dates are enough: lin3xw7_clock.lean_fast with s = 4, because 8k+64+8(k-3) <= 8 * 2^(k-3) * 4.  So those theorems lose the premise on the date and keep their range.  Below lin3xu0_walk: no import cycle. *)
From L3 Require lin3xu0_row lin3xw3_low lin3xw7_clock lin3xw7_ready lin3xe2_row lin3f56_lean lin3f27_link.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Lemma edge_pow m : 16*(m+7)+40<=32*2^(m+4).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+4) with (S (m+4)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_lean k j u : 7<=k -> j+4<=k -> 8<=u -> rU k j<=u ->
 lin3f56_lean.clearOK (rD k j) (rR k j) u /\ lin3f27_link.paidOK (rD k j) (rR k j) u /\ lin3f27_link.midOK (rD k j) (rR k j) u /\ lin3f27_link.leanOK (rD k j) (rR k j) u.
Proof.
 intros K J U8 U. destruct (Nat.le_gt_cases (j+5) k) as [J5|J5];[exact (lin3xw7_ready.row_lean3 k (k-7) j u ltac:(lia) J5 U)|].
 assert (E:8*k+64+8*S j<=8*2^S j*4).
 { pose proof (edge_pow (k-7)) as L. replace (k-7+7) with k in L by lia. replace (k-7+4) with (S j) in L by lia. lia. }
 exact (lin3xw7_clock.lean_fast (rD k j) (rR k j) k (S j) u 4 K ltac:(lia) (lin3xu0_row.row_size k j K J)
   (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_plain k j K J) (lin3xu0_row.row_rapid k j K J) E ltac:(lia) ltac:(lia)).
Qed.
Theorem row_clear k j u : 7<=k -> j+4<=k -> 8<=u -> rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J U8 U. exact (proj1 (row_lean k j u K J U8 U)). Qed.
Theorem row_ready k j : 7<=k -> j+4<=k -> 9<=rU k j -> rU k j<rM k j -> lin3xe2_row.ready (rD k j) (rR k j) (rU k j) (S j).
Proof.
 intros K J U8 L. unfold lin3xe2_row.ready.
 split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact (lin3xu0_row.row_money k j K)|].
 split;[exact (lin3xu0_row.row_lam k j K J)|]. split;[exact (lin3xu0_row.row_rapid k j K J)|]. split;[exact (lin3xu0_row.row_lined k j K J)|].
 split;[exact (lin3xu0_row.row_marked k j K J L)|]. split;[exact (lin3xu0_row.row_digit k j K J)|].
 split;[lia|]. split;[exact (lin3xu0_row.row_fund k j K J)|exact (row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia))].
Qed.
(* row two meets the old bound at every level: 52 * 4^(k-5) >= 32k+163 *)
Lemma zero_pow m : 32*(m+7)+163<=52*4^(m+2).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+2) with (S (m+2)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_zero_big k : 7<=k -> 2*(16*k+80)<=rU k 0.
Proof.
 intro K. pose proof (zero_pow (k-7)) as L. replace (k-7+7) with k in L by lia. replace (k-7+2) with (k-5-0) in L by lia.
 exact (lin3xw7_ready.bound_auto k (k-7) 0 ltac:(lia) ltac:(lia) L).
Qed.
(* row three: from k = 8 on by the floor; at k = 7 its date, when it is not the deadline, is 207, 3 mod 4, so it is never Spent *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3w48_pow lin3w11_mass.
From L3 Require lin3w48_c_w18_two lin3e573_order.
Local Open Scope nat_scope.
(* an untied row's date from its two tests, without its deadline *)
Lemma untied_date k j h : 7<=k -> j+4<=k -> rU k j<rM k j -> safeN k j h -> lin3w48_c_w18_two.over3N k j (S h) (S h/2) -> rU k j=S h.
Proof.
 intros K J L S0 T2. pose proof (lin3xu0_row.row_is k j K J) as R.
 pose proof (lin3w48_c_w18_two.row_over3 k j _ _ (S h) (S h/2) K R (half_le (S h)) T2) as Ov. change (lin3e573_order.valueAt (rD k j) (rR k j) (S h) (S h/2)) with (rowPrice (rD k j) (rR k j) (S h)) in Ov.
 destruct (lin3xu0_row.date_stop k j K) as (_ & [E|D] & _);[lia|].
 assert (G:h<rU k j). { destruct (Nat.lt_ge_cases h (rU k j)) as [H|H];[exact H|]. pose proof (lin3xu0_row.row_safe k j h K J S0 (rU k j) H). lia. }
 exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j _ K J Ov)).
Qed.
Lemma seven_three k : k=7 -> rU k 1<rM k 1 -> rU k 1 mod 4=3.
Proof.
 intros E7 L. assert (K:7<=k) by lia. assert (J:1+4<=k) by lia.
 assert (T1:safeE (direct k (pK k) 1) 206 (pK k)=true) by (rewrite E7;vm_compute;reflexivity).
 assert (T2:over3E (direct k (pK k) 1) 207 103 (pK k)=true) by (rewrite E7;vm_compute;reflexivity).
 rewrite safe_e in T1. rewrite over3_e in T2. clear E7.
 assert (H:exists h,Z.of_nat h=206%Z /\ Z.of_nat (S h)=207%Z /\ Z.of_nat (S h/2)=103%Z /\ S h mod 4=3) by (exists 206;vm_compute;auto). destruct H as (h & H1 & H2 & H3 & H4).
 rewrite (untied_date k 1 h K J L (safe_test k 1 h _ (pK k) K eq_refl H1 T1) (lin3w48_c_w18_two.over3_test k 1 (S h) (S h/2) _ _ (pK k) K eq_refl H2 H3 (half_le (S h)) T2)). exact H4.
Qed.
Lemma one_pow m : 32*(m+8)+163<=52*4^(m+2).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+2) with (S (m+2)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_three_big k : 7<=k -> rU k 1<rM k 1 -> rU k 1 mod 4=2 -> 2*(8*k+64)<=rU k 1.
Proof.
 intros K L M. destruct (Nat.eq_dec k 7) as [E|N]. { rewrite (seven_three k E L) in M. discriminate M. }
 pose proof (one_pow (k-8)) as P. replace (k-8+8) with k in P by lia. replace (k-8+2) with (k-5-1) in P by lia.
 pose proof (lin3xw7_ready.bound_auto k (k-7) 1 ltac:(lia) ltac:(lia) P). lia.
Qed.
