(* lin3yb1_mnum (stage lin3yb1, by hand): THE NUMBERS OF THE LINE'S ROOT PRICE, any date C at which the root limit fails first (firstOverL true k C), k >= 7.
   lx k C = valueAt (lowD k 3) (due true k 0) C (markerAt 2 C): lin3x05_guard.contact with the line's seed.
   lx_res : lx = dc mod 4^(k+6);  lx_nums : the frame's sizes, lx = 3 mod 4, 0 <= lx;  lx_two : 2^(16 a) divides 3 lx + 1192 4^k + 23, a = C/2, when 16 a + 18 <= pK k;
   lx_toll : lx is not within W below the toll;  lx_below, lx_exact : no price in the two thin sets about 15 A = 512 X.
   Twins of lin3xx0_contact, lin3xx1_rest, lin3xx1_cover, lin3xx1_exact, lin3xx4_even: the same proofs, the seed enters only through its mass.  No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump lin3e41_tow.
From L3 Require lin3xx0_contact lin3xx0_root lin3xx1_num lin3xx1_cover lin3e573_order lin3e555_order lin3e257_measured lin3h15_e504_hist lin3h15_e504_class lin3h15_base lin3h68_root lin3h70_root lin3e259_index lin3e27_geo lin3e38_k2 lin3e38_win lin3e38_fin lin3e38_lvl
 lin3e35_hcr lin3e83_law lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e669_align lin3e774_residue lin3e772_index lin3ex5_tie.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Local Notation P k := (lin3e223_place.upperP k).
Definition lx (k C:nat) : Z := lin3e573_order.valueAt (d0 k) (r0 k) C (lin3e259_index.markerAt 2 C).
Lemma mark_le C : (1<=C)%nat -> (lin3e259_index.markerAt 2 C<=C)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
Theorem lx_res k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> lx k C mod lin3e9_inv.mZ (dh (d0 k))=dc (d0 k).
Proof.
 intros K F C1. pose proof (lin3h70_root.bottom_ageL true k C K F) as Age. pose proof (mark_le C C1) as MC.
 assert (Hm:(2*lin3e259_index.markerAt 2 C<=S C)%nat) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 unfold lx. rewrite lin3h70_root.bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class true k (S C) (lin3e259_index.markerAt 2 C) ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem lx_nums k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat ->
 lin3e38_sz.RegSz (P k) /\ lin3e39_sz.ChSz (P k) /\ (P k mod 4=0)%nat /\ lx k C mod 4=3 /\ 0<=lx k C.
Proof.
 intros K F C1. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof (mark_le C C1) as MC.
 pose proof (lin3e669_align.floor_value _ _ C _ V MC) as A0. change (lin3e38_fin.lo2K k<=lx k C) in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2)%nat. unfold lin3e223_place.upperP,Pnx. lia. }
 split;[|lia].
 pose proof (lx_res k C K F C1) as Res. change (lx k C mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k) in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (lx k C) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=4*e) by (exists (4^Z.of_nat (k+5));unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (lx k C mod (4*e)) (lx k C/(4*e)). clear. intros. lia.
Qed.
(* THE CONGRUENCE *)
Lemma mark_gap C : (1<=C)%nat -> (C-lin3e259_index.markerAt 2 C=C/2)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. Qed.
Lemma mass_line k u j : (7<=k)%nat -> (j<=u)%nat ->
 lin3e573_order.capital (d0 k) (lin3e573_order.valueAt (d0 k) (r0 k) u j)=lin3e555_order.gainAt (lin3e41_tow.dlam (d0 k)) u j*lin3e573_order.capital (d0 k) (r0 k).
Proof. intros K J. exact (lin3e573_order.mass_mark (d0 k) (r0 k) u j (lin3xx0_contact.t1 k ltac:(lia)) J). Qed.
Lemma mass_form k x : lin3e573_order.capital (d0 k) x=(lam2-1)*x+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite lin3xx0_contact.mm2,lin3xx0_contact.mm3. reflexivity. Qed.
Section Two.
Variables (k C:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis C1 : (1<=C)%nat.
Local Notation x := (lx k C).
Local Notation a := (Z.of_nat (C/2)).
Hypothesis Ra : 16*a+18<=lin3e83_law.pK k.
Lemma lx_cap : (2^(16*a) | lin3e38_k2.kap2K k+(lam2-1)*x).
Proof.
 pose proof (mass_line k C _ K (mark_le C C1)) as M. fold (lx k C) in M.
 rewrite mass_form,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M. rewrite (mark_gap C C1) in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. lia.
Qed.
Theorem lx_two : (2^(16*a) | 3*x+1192*4^Z.of_nat k+23).
Proof.
 pose proof lx_cap as D1.
 destruct (lin3xx0_contact.kap_lin k x ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (PbK k)=lin3e83_law.pK k+1) by (unfold PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (PK k)=2*lin3e83_law.pK k+2) by (unfold PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (PK k))+2040*4^Z.of_nat (S (2*PK k+3))-510*4^Z.of_nat (S (2*PK k+4))+30600*2^Z.of_nat (PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;lia. - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*x+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*x+1192*4^Z.of_nat k+23)=3*(255*(x-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
Qed.
Lemma room_two : 0<=16*a<=2*Z.of_nat (P k)+5.
Proof. assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia. Qed.
Theorem lx_toll W : 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(16*a) -> x<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-x.
Proof.
 intros W0 H L. pose proof room_two as R. destruct (lx_nums k C K F C1) as (Rg & _).
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 assert (Fa:2^(16*a)<=Z.abs (3*(lin3e227_upper.tollL (P k)-x)-640*4^Z.of_nat k-123)).
 { apply (lin3xx0_root.toll_far (16*a) (Z.of_nat k) (Z.of_nat (P k)) x);[lia|lia|lia|lia|exact (lin3xx0_contact.upper_u k ltac:(lia))| |exact lx_two].
   unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia. }
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-x)) as [M|M];[exact M|exfalso]. lia.
Qed.
Theorem lx_far : 2^(16*a)<=Z.abs (3*(15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k))+38400*4^Z.of_nat k+7860).
Proof.
 pose proof room_two as R. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
 apply (lin3xx0_root.below_far (16*a) (Z.of_nat k) (Z.of_nat (P k)) x);[lia|lia|lia|lia|exact (lin3xx0_contact.upper_u k ltac:(lia))|exact lx_two].
Qed.
Theorem lx_near W : 0<=W -> 3*W+38400*4^Z.of_nat k+7860<2^(16*a) -> W<Z.abs (15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k)).
Proof.
 intros W0 H. pose proof lx_far as Fa. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (Z.abs (15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k)))) as [L|L];[exact L|exfalso]. lia.
Qed.
Theorem lx_class : exists i,15*lin3e772_index.chargeAt (P k) x-512*4^Z.of_nat (P k)=(3*i+1)*2^(16*a)-12800*4^Z.of_nat k-2620.
Proof.
 assert (Pz:Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,Pnx,PK,lin3e83_law.pK;lia).
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu. assert (A0:0<=a) by lia.
 destruct lx_two as [r Er]. set (e:=a) in *. replace (16*e) with (2*(8*e)) in * by ring.
 assert (Ev:2^(2*(8*e))=4^(8*e)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Er|-*.
 assert (Xs:4^Z.of_nat (P k)=4^(8*e)*4^(Z.of_nat (P k)-8*e)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 destruct (lin3xx1_num.four_mod3 (8*e) ltac:(lia)) as (y & Ey). destruct (lin3xx1_num.four_mod3 (Z.of_nat (P k)-8*e) ltac:(lia)) as (w & Ew).
 destruct (lin3xx1_cover.u_mod3 k) as (m & M0 & Em).
 set (V:=4^(8*e)) in *. set (W:=4^(Z.of_nat (P k)-8*e)) in *.
 assert (RV:r*V=3*(r*y)+r) by (rewrite Ey;ring).
 assert (R3:exists s,r=3*s) by (exists (x+1192*m+405-r*y);lia).
 destruct R3 as (s & Es). exists (20*s-512*w-171). unfold lin3e772_index.chargeAt. rewrite Xs,Ew.
 replace (15*(12*Z.of_nat (P k)+16+4*x)) with (5*(3*Z.of_nat (P k))*12+240+20*(3*x)) by ring.
 replace (3*x) with (r*V-1192*4^Z.of_nat k-23) by lia. rewrite Pu,Es. ring.
Qed.
Theorem lx_exact t : (2*t<=P k)%nat -> 2^(16*a)<=8*lin3e774_residue.scale (P k-2*t) ->
 15*lin3e772_index.chargeAt (P k) x=512*lin3e774_residue.scale (P k)+8*lin3e774_residue.scale (P k-2*t)-12800*4^Z.of_nat k-2620 -> False.
Proof.
 intros T2 Lo E. unfold lin3e774_residue.scale in *. destruct lx_class as (i & Ei). assert (A0:0<=a) by lia. set (e:=a) in *. replace (16*e) with (2*(8*e)) in * by ring.
 assert (Ev:2^(2*(8*e))=4^(8*e)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Lo,Ei.
 set (n:=Z.of_nat (P k-2*t)) in *. assert (N0:0<=n) by lia.
 assert (Eq:8*4^n=(3*i+1)*4^(8*e)) by lia. clear E Ei.
 assert (D0:0<4^(8*e)) by (apply Z.pow_pos_nonneg;lia).
 destruct (Z_le_gt_dec (8*e) n) as [G|G].
 - replace (4^n) with (4^(n-8*e)*4^(8*e)) in Eq by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
   destruct (lin3xx1_num.four_mod3 (n-8*e) ltac:(lia)) as (w & Ew). rewrite Ew in Eq.
   assert (8*(3*w+1)=3*i+1) by (apply (Z.mul_reg_r _ _ (4^(8*e)));lia). lia.
 - destruct (Z.eq_dec n (8*e-1)) as [H|H].
   + replace (4^(8*e)) with (4*4^n) in Eq by (rewrite H,<-(Z.pow_succ_r 4 (8*e-1)) by lia;f_equal;ring).
     assert (Pn:0<4^n) by (apply Z.pow_pos_nonneg;lia). assert (2=3*i+1) by (apply (Z.mul_reg_r _ _ (4*4^n));lia). lia.
   + assert (Hs:16*4^n<=4^(8*e)) by (replace (4^(8*e)) with (16*4^n*4^(8*e-n-2)) by (change 16 with (4^2);rewrite <-!Z.pow_add_r by lia;f_equal;ring);
       pose proof (Z.pow_pos_nonneg 4 (8*e-n-2) ltac:(lia) ltac:(lia));pose proof (Z.pow_pos_nonneg 4 n ltac:(lia) N0);nia).
     lia.
Qed.
End Two.
