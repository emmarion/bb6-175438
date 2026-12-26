(* lin3xx1_cover (lin3xx1, 2026-12-25): THE THIN SET OF THE COLLISION CELL HOLDS NO REAL LEVEL, AND THE ROOT COVER WITHOUT IT.
   cell_thin7_empty : ~ lin3xw8b_cover.GAP_cell_thin7 k for every k >= 7 (the rest is lin3xx1_rest.restForm, positive, with the 2-adic residue
                      of lin3xx1_rest.rest_two_adic; lin3xx1_num.thin7_none then misses every window; 2^(8(C-3)) is far above the windows).
   root_cover8      : lin3xw8b_cover.root_cover7 with GAP_cell_thin7 removed.  The good case ROOT_OK is a walk of the machine.
   contact_above    : for the odd root's contact, |3(15A - 512X - 8 4^m) + 38400 4^k + 7860| >= 2^(8(C-1)) whenever 8(C-1) <= 2m + 3:
                      the one point of lin3xv9_cover.thinAbove that lin3xx0's congruence leaves is not a multiple of 3, so it is no contact either.
   Not a statement that the machine never halts. *)
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e223_place lin3e671_law lin3e221_loop lin3e20_zone lin3e35_kap.
From L3 Require lin3xx1_num lin3xx1_rest lin3xx0_contact lin3xx0_root lin3xw8b_cover lin3xw8b_num lin3xw8_pick lin3xw8_root lin3xv9_cover lin3xv2_cover lin3xw8_cover
 lin3ya8_z_xv2_cover lin3xs4_parts lin3xu3_num lin3e35_hcr lin3e38_lvl lin3e42_fast lin3e83_law lin3e714_train lin3x05_guard lin3e772_index lin3e774_residue lin3e38_k2 lin3e668_law lin3e557_fields.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma size_ok k d : (7<=k)%nat -> 20*Z.of_nat k+999<=d ->
 12*lin3xw8b_num.thinF (upperP k)+16000*4^Z.of_nat k+5000<2^(2*(8*d)).
Proof.
 intros K D. pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 set (u:=4^Z.of_nat k) in *. set (p:=Z.of_nat (upperP k)) in *.
 assert (U1:4<=u) by (unfold u;pose proof (Z.pow_le_mono_r 4 1 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (U2:4*u<=u^2) by (rewrite Z.pow_2_r;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Lm:Z.of_nat (lin3e714_train.limit (upperP k))=(4*p+16)^2) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 unfold lin3xw8b_num.thinF. rewrite Lm.
 assert (S1:(4*p+16)^2+2<=62501*u^2).
 { assert ((4*p+16)^2<=(250*u)^2) by (apply Z.pow_le_mono_l;lia). lia. }
 assert (S2:((4*p+16)^2+2)^4<=(62501*u^2)^4) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:(62501*u^2)^4=62501^4*u^8) by ring.
 assert (U8:u<=u^8) by (replace (u^8) with (u*u^7) by ring;assert (1<=u^7) by (change 1 with (1^7);apply Z.pow_le_mono_l;lia);clear - U1 H;nia).
 assert (Tw:2^(2*(8*d))=2^80*2^(16*d-80)) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 assert (Tk:2^80*u^8<=2^80*2^(16*d-80)).
 { apply Z.mul_le_mono_nonneg_l;[lia|]. replace (u^8) with (2^(16*Z.of_nat k)) by (unfold u;rewrite <-Z.pow_mul_r by lia;rewrite lin3xx0_root.pow4_two by lia;f_equal;lia).
   apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma u_mod3 k : exists m,0<=m /\ 4^Z.of_nat k=3*m+1.
Proof. destruct (lin3xx1_num.four_mod3 (Z.of_nat k) ltac:(lia)) as (y & E). exists y. split;[|exact E]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia. Qed.
Theorem cell_thin7_empty k : (7<=k)%nat -> ~lin3xw8b_cover.GAP_cell_thin7 k.
Proof.
 intros K (M & (Lo & Hi) & T).
 assert (Odd:(rootDate k mod 2=1)%nat) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xx1_rest.rest_form k K M ltac:(lia) Hi) as (Rf & Pos).
 destruct (lin3xx1_rest.rest_two_adic k K M) as (Cd & Dk & Dp & Dv).
 set (d:=lin3e557_fields.rootAge (S (lin3e668_law.finalCall (rootDate k)))) in *.
 assert (Ra:lin3xw8_root.restAt k=Z.to_N (lin3xx1_rest.restForm k)) by (rewrite <-Rf;symmetry;apply N2Z.id).
 rewrite Ra in T.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & Ch & _). change (lin3e38_lvl.PL k 1) with (upperP k) in Rg,Ch.
 assert (Nd:lin3xw8_pick.needR (upperP k)=8*Z.of_N (lin3b1_jump.LpN (2*upperP k+2))-6*Z.of_nat (upperP k)-4).
 { pose proof (lin3xu3_num.need_form (upperP k) Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*upperP k+2)) as E.
   replace (Z.of_nat (S (2*upperP k+2))) with (3+(Z.of_nat (upperP k)+Z.of_nat (upperP k))) in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E.
   unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia. }
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 exact (lin3xx1_num.thin7_none (upperP k) (4^Z.of_nat k) (8*Z.of_nat d) (lin3xx1_rest.restForm k) (lin3xx0_contact.upper_u k ltac:(lia)) (u_mod3 k)
   ltac:(lia) ltac:(lia) ltac:(replace (2*(8*Z.of_nat d)) with (16*Z.of_nat d) by ring;exact Dv) Pos Nd (size_ok k (Z.of_nat d) K ltac:(lia)) T).
Qed.
Section Cover8.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypotheses (Kz:k=(z+7)%nat) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem root_cover8 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xw8b_cover.root_cover7 n0 z Kz P64 mm V) as [O|[G|[G|[G|[G|G]]]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. left. exact G.
 - exfalso. exact (cell_thin7_empty k ltac:(lia) G).
 - do 3 right. left. exact G.
 - do 4 right. exact G.
Qed.
End Cover8.
Theorem contact_above k m : (7<=k)%nat -> (rootDate k mod 2=1)%nat -> 0<=m -> 8*(Z.of_nat (rootDate k)-1)<=2*m+3 ->
 2^(8*(Z.of_nat (rootDate k)-1))<=Z.abs (3*(15*lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)-512*4^Z.of_nat (upperP k)-8*4^m)+38400*4^Z.of_nat k+7860).
Proof.
 intros K Odd M0 Vm. destruct (lin3xx1_rest.odd_window2 k K Odd) as (a & A0 & Ra & Cz).
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 unfold lin3e772_index.chargeAt.
 exact (lin3xx1_num.above_far (8*(Z.of_nat (rootDate k)-1)) (Z.of_nat (upperP k)) (4^Z.of_nat k) (lin3x05_guard.contact k) m ltac:(lia) M0 ltac:(lia) Vm (lin3xx0_contact.upper_u k ltac:(lia)) (u_mod3 k) (lin3xx0_contact.contact_two_adic k K Odd)).
Qed.
(* the exact class: 15 A - 512 X = (3i+1) 2^(8(C-1)) - 12800 4^k - 2620.  So |15 A - 512 X| >= 2^(8(C-1)) - 12800 4^k - 2620 at every real odd root. *)
Theorem contact_class k : (7<=k)%nat -> (rootDate k mod 2=1)%nat -> exists i,
 15*lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)-512*4^Z.of_nat (upperP k)=(3*i+1)*2^(8*(Z.of_nat (rootDate k)-1))-12800*4^Z.of_nat k-2620.
Proof.
 intros K Odd. destruct (lin3xx1_rest.odd_window2 k K Odd) as (a & A0 & Ra & Cz).
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 destruct (lin3xx0_contact.contact_two_adic k K Odd) as [r Er]. rewrite Cz in Er|-*. replace (8*(2*a+1-1)) with (2*(8*a)) in * by ring.
 assert (Ev:2^(2*(8*a))=4^(8*a)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Er|-*.
 assert (Xs:4^Z.of_nat (upperP k)=4^(8*a)*4^(Z.of_nat (upperP k)-8*a)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 destruct (lin3xx1_num.four_mod3 (8*a) ltac:(lia)) as (y & Ey). destruct (lin3xx1_num.four_mod3 (Z.of_nat (upperP k)-8*a) ltac:(lia)) as (w & Ew).
 destruct (u_mod3 k) as (m & M0 & Em).
 set (V:=4^(8*a)) in *. set (W:=4^(Z.of_nat (upperP k)-8*a)) in *.
 assert (RV:r*V=3*(r*y)+r) by (rewrite Ey;ring).
 assert (R3:exists s,r=3*s) by (exists (lin3x05_guard.contact k+1192*m+405-r*y);lia).
 destruct R3 as (s & Es). exists (20*s-512*w-171). unfold lin3e772_index.chargeAt. rewrite Xs,Ew.
 replace (15*(12*Z.of_nat (upperP k)+16+4*lin3x05_guard.contact k)) with (5*(3*Z.of_nat (upperP k))*12+240+20*(3*lin3x05_guard.contact k)) by ring.
 replace (3*lin3x05_guard.contact k) with (r*V-1192*4^Z.of_nat k-23) by lia. rewrite Pu,Es. ring.
Qed.
