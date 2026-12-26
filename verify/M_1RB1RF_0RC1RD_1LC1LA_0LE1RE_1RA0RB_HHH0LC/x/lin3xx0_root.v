(* lin3xx0_root (exploration stage lin3xx0, 2026-12-25): THE CONTACT OF AN ODD ROOT IS 2-ADICALLY FIXED TO 8(C-1) BINARY PLACES, and two thin sets of the root
   cover (lin3xv9: thinBelow at 15 A = 512 X, thinToll at the toll) are therefore far from every real contact once the strips are counted to depth 4C.
   contact_two_adic : 2^(8(C-1)) divides 3 contact + 1192 4^k + 23   (C = rootDate k odd, every k >= 7; from mass_mark, kap2_form, CON_K, crK)
   below_far        : pure integers: such an x has |3 (15 A - 512 4^P) + 38400 4^k + 7860| >= 2^V        (A = 12P+16+4x, 3P = 184 4^k - 40)
   toll_far         : pure integers: |3 (toll - x) - 640 4^k - 123| >= 2^V                                    (3 toll = 8 4^(P+1) - 20 - 9P)
   contact_below_far, contact_toll_far : the two for the real contact, V = 8(C-1).
   Exact integers, level a variable, no level cap, no number width.  Not a statement that the machine never halts. *)
From Coq Require Import ZArith Arith Lia Znumtheory.
From L3 Require lin3e38_k2 lin3e573_order lin3e255_tick lin3e257_measured lin3x05_guard lin3e555_order lin3e259_index lin3exg_class lin3e35_hcr lin3e38_sz lin3e227_upper lin3ex5_tie lin3e83_law lin3e223_place lin3e41_tow lin3e27_geo lin3e671_law lin3e35_kap lin3e20_zone lin3b1_jump lin3e504_hist.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Lemma pow4_two n : 0<=n -> 4^n=2^(2*n).
Proof. intro N. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma div_pow2 v e c : 0<=v<=e -> (2^v | c*2^e).
Proof. intro H. apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. exact H. Qed.
Lemma odd_rel v m : 0<=v -> Z.odd m=true -> rel_prime (2^v) m.
Proof.
 intros V O. apply rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r;[exact V|]. apply Zgcd_1_rel_prime.
 rewrite Z.gcd_comm,<-Z.gcd_mod by lia. rewrite Zmod_odd,O. reflexivity.
Qed.
Lemma four_mod5 n : 0<=n -> 4^n mod 5=1 \/ 4^n mod 5=4.
Proof.
 revert n. apply natlike_ind;[left;reflexivity|]. intros m M IH. rewrite Z.pow_succ_r by exact M. rewrite Z.mul_mod by discriminate.
 destruct IH as [-> | ->];[right|left];reflexivity.
Qed.
Lemma four_mod3 n : 0<=n -> 4^n mod 3=1.
Proof.
 revert n. apply natlike_ind;[reflexivity|]. intros m M IH. rewrite Z.pow_succ_r by exact M. rewrite Z.mul_mod by discriminate. rewrite IH. reflexivity.
Qed.

(* ---- pure integers *)
Theorem below_far V k P x : 0<=V -> 0<=P -> V<=2*P+9 -> 0<=k -> 3*P=184*4^k-40 -> (2^V | 3*x+1192*4^k+23) ->
 2^V<=Z.abs (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860).
Proof.
 intros V0 P0 VP K0 HP D. set (E:=3*x+1192*4^k+23) in *.
 replace (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860) with (60*E-1536*4^P) by (unfold E;lia).
 destruct (Z.le_gt_cases (2^V) (Z.abs (60*E-1536*4^P))) as [H|H];[exact H|exfalso].
 apply lin3ex5_tie.small_multiple in H;[|exact V0|].
 - pose proof (four_mod5 P P0) as M. pose proof (Z.div_mod (4^P) 5 ltac:(discriminate)) as Q. destruct M as [M|M];rewrite M in Q;lia.
 - apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D|]. rewrite pow4_two by exact P0.
   replace (1536*2^(2*P)) with (3*2^(2*P+9)) by (rewrite Z.pow_add_r by lia;change (2^9) with 512;ring). apply div_pow2. lia.
Qed.
Theorem toll_far V k P x tl : 0<=V -> 0<=P -> V<=2*P+5 -> 0<=k -> 3*P=184*4^k-40 -> 3*tl=8*4^(P+1)-20-9*P -> (2^V | 3*x+1192*4^k+23) ->
 2^V<=Z.abs (3*(tl-x)-640*4^k-123).
Proof.
 intros V0 P0 VP K0 HP HT D. set (E:=3*x+1192*4^k+23) in *.
 replace (3*(tl-x)-640*4^k-123) with (8*4^(P+1)-E) by (unfold E;lia).
 destruct (Z.le_gt_cases (2^V) (Z.abs (8*4^(P+1)-E))) as [H|H];[exact H|exfalso].
 apply lin3ex5_tie.small_multiple in H;[|exact V0|].
 - pose proof (four_mod3 (P+1) ltac:(lia)) as M1. pose proof (four_mod3 k K0) as M2.
   pose proof (Z.div_mod (4^(P+1)) 3 ltac:(discriminate)) as Q1. pose proof (Z.div_mod (4^k) 3 ltac:(discriminate)) as Q2.
   rewrite M1 in Q1. rewrite M2 in Q2. unfold E in H. lia.
 - apply Z.divide_sub_r;[|exact D]. rewrite pow4_two by lia.
   replace (8*2^(2*(P+1))) with (1*2^(2*P+5)) by (rewrite (Z.pow_add_r 2 (2*P)) by lia;rewrite (Z.mul_add_distr_l 2 P 1),(Z.pow_add_r 2 (2*P)) by lia;change (2^5) with 32;change (2^(2*1)) with 4;ring). apply div_pow2. lia.
Qed.

