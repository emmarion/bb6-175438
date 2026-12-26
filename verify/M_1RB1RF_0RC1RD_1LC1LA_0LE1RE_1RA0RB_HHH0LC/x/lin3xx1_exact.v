(* lin3xx1_exact (lin3xx1, 2026-12-25): THE EXACT POINTS ABOVE 512 X HOLD NO REAL CONTACT, AND THE ROOT COVER WITHOUT BOTH THIN SETS.
   exact_empty : ~ lin3xx3_cover.thinAboveExact k at every odd root, k >= 7.  By lin3xx1_cover.contact_class, 15A - 512X = (3i+1) 2^V - 12800 4^k - 2620 (V = 8(C-1));
                 the point would need 8 4^(P-2t) = (3i+1) 2^V with 2^V <= 8 4^(P-2t), so 3i + 1 = 2^(odd) = 2 mod 3: impossible.  (Simpler: 15A is a multiple of 3.)
   root_cover9 : lin3xx3_cover.root_cover8 without GAP_cell_thin7 (lin3xx1_cover.cell_thin7_empty) and without GAP_thin_odd8 (exact_empty).
   Not a statement that the machine never halts. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e223_place lin3e671_law lin3e221_loop.
From L3 Require lin3xx1_num lin3xx1_rest lin3xx1_cover lin3xx3_cover lin3xx0_contact lin3e774_residue lin3e772_index lin3x05_guard lin3e83_law
 lin3xs4_parts lin3ya8_z_xv2_cover lin3xv2_cover lin3xw8_cover lin3xw8b_cover lin3e20_zone lin3e35_kap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem exact_empty k : (7<=k)%nat -> (rootDate k mod 2=1)%nat -> ~lin3xx3_cover.thinAboveExact k.
Proof.
 intros K Odd (t & T2 & Lo & E). unfold lin3e774_residue.scale in *.
 destruct (lin3xx1_cover.contact_class k K Odd) as (i & Ei).
 destruct (lin3xx1_rest.odd_window2 k K Odd) as (a & A0 & Ra & Cz). rewrite Cz in Lo,Ei.
 replace (8*(2*a+1-1)) with (2*(8*a)) in Lo,Ei by ring.
 assert (Ev:2^(2*(8*a))=4^(8*a)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Lo,Ei.
 set (n:=Z.of_nat (upperP k-2*t)) in *. assert (N0:0<=n) by lia.
 assert (Eq:8*4^n=(3*i+1)*4^(8*a)) by lia. clear E Ei.
 assert (D0:0<4^(8*a)) by (apply Z.pow_pos_nonneg;lia).
 destruct (Z_le_gt_dec (8*a) n) as [G|G].
 - replace (4^n) with (4^(n-8*a)*4^(8*a)) in Eq by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
   destruct (lin3xx1_num.four_mod3 (n-8*a) ltac:(lia)) as (w & Ew). rewrite Ew in Eq.
   assert (8*(3*w+1)=3*i+1) by (apply (Z.mul_reg_r _ _ (4^(8*a)));lia). lia.
 - destruct (Z.eq_dec n (8*a-1)) as [H|H].
   + replace (4^(8*a)) with (4*4^n) in Eq by (rewrite H,<-(Z.pow_succ_r 4 (8*a-1)) by lia;f_equal;ring).
     assert (Pn:0<4^n) by (apply Z.pow_pos_nonneg;lia). assert (2=3*i+1) by (apply (Z.mul_reg_r _ _ (4*4^n));lia). lia.
   + assert (Hs:16*4^n<=4^(8*a)) by (replace (4^(8*a)) with (16*4^n*4^(8*a-n-2)) by (change 16 with (4^2);rewrite <-!Z.pow_add_r by lia;f_equal;ring);
       pose proof (Z.pow_pos_nonneg 4 (8*a-n-2) ltac:(lia) ltac:(lia));pose proof (Z.pow_pos_nonneg 4 n ltac:(lia) N0);nia).
     lia.
Qed.
Section Cover9.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Hypotheses (Kz:k=(z+7)%nat) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem root_cover9 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xx3_cover.root_cover8 n0 z Kz P64 mm V) as [O|[G|[G|[G|[G|G]]]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. left. exact G.
 - exfalso. exact (lin3xx1_cover.cell_thin7_empty k ltac:(lia) G).
 - exfalso. destruct G as (Odd & _ & G). exact (exact_empty k ltac:(lia) Odd G).
 - do 3 right. exact G.
Qed.
End Cover9.
