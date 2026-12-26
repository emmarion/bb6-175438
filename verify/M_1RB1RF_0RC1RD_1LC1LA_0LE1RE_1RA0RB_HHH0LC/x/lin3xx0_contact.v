(* lin3xx0_contact (exploration stage lin3xx0, 2026-12-25): the 2-adic congruence of the odd root's contact, and the two thin sets it keeps away.
   contact_two_adic : 2^(8(C-1)) divides 3 contact + 1192 4^k + 23, C = rootDate k odd, every k >= 7.  Not a statement that the machine never halts. *)
From Coq Require Import ZArith Arith Lia Znumtheory.
From L3 Require lin3e42_fast lin3e38_lvl lin3e38_sz lin3e227_upper lin3e772_index lin3e774_residue lin3e223_place lin3e20_zone lin3ex5_tie lin3xx0_root lin3e38_k2 lin3e573_order lin3e255_tick lin3e257_measured lin3x05_guard lin3e555_order lin3e259_index lin3exg_class lin3e35_hcr lin3e83_law lin3e41_tow lin3e27_geo lin3e671_law lin3e35_kap lin3e504_hist.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation pow4_two := lin3xx0_root.pow4_two.
Local Notation div_pow2 := lin3xx0_root.div_pow2.
Local Notation odd_rel := lin3xx0_root.odd_rel.
(* ---- the real contact *)
Local Notation C k := (lin3e671_law.rootDate k).
Local Notation contact := lin3x05_guard.contact.
Lemma kap_lin k c : (3<=k)%nat -> exists Cn,
 3*Cn=54*Z.of_nat (lin3e35_kap.PK k)+39-48*4^Z.of_nat (S (lin3e35_kap.PK k))-8*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))+2*4^Z.of_nat (S (2*lin3e35_kap.PK k+4)) /\
 lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*c=267911425*(255*(c-4-Cn)+10*lin3e35_hcr.crK k).
Proof. intro K. eexists. split. 2:{ unfold lin3e38_k2.kap2K. apply lin3e38_k2.kap2_form. } apply lin3e38_k2.CON_K. exact K. Qed.
Lemma lam_div a m g : 0<=a -> (2^(16*a) | m*lin3e27_geo.lam2^a*g).
Proof. intro A. rewrite (lin3ex5_tie.lam2_split a A). apply Z.divide_mul_l. apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_refl. Qed.
Lemma ident x u Pn Q1 Q2 Q3 T CON cr : 3*CON=54*Pn+39-48*Q1-8*Q2+2*Q3 -> 3*Pn=46*u-16 -> cr=1020*T+17170*u-1819 ->
 255*(3*x+1192*u+23)=3*(255*(x-4-CON)+10*cr)-(12240*Q1+2040*Q2-510*Q3+30600*T).
Proof. intros. lia. Qed.
Lemma odd_window k : (7<=k)%nat -> (C k mod 2=1)%nat -> exists a,2<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (C k)=2*a+1.
Proof.
 intros K Odd. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (_ & Ra).
 exists a. split;[exact A2|]. split;[exact Ra|]. clear W. destruct ev.
 - exfalso. rewrite Dt in Odd. replace (2*a+0) with (2*a) in Odd by ring.
   rewrite Z2Nat.inj_mul in Odd by lia. change (Z.to_nat 2) with 2%nat in Odd. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Odd. discriminate.
 - rewrite Dt. lia.
Qed.
Lemma mm2 k : lin3e41_tow.dlam (lin3e257_measured.lowD k 3) = lin3e27_geo.lam2. Proof. reflexivity. Qed.
Lemma mm3 k : lin3e41_tow.dkap (lin3e257_measured.lowD k 3) = lin3e38_k2.kap2K k. Proof. reflexivity. Qed.
Lemma mm4 k : lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) (lin3e259_index.markerAt 2 (C k)) = contact k. Proof. reflexivity. Qed.
Lemma jz (c:nat) a : 0<=a -> Z.of_nat c=2*a+1 -> Z.of_nat (lin3e259_index.markerAt 2 c)=a+1 /\ (lin3e259_index.markerAt 2 c<=c)%nat /\ Z.of_nat (c-lin3e259_index.markerAt 2 c)=a.
Proof.
 intros A Cz. unfold lin3e259_index.markerAt. assert (E:(c=2*Z.to_nat a+1)%nat) by lia. subst c.
 replace (2-2+(2*Z.to_nat a+1+1)/2)%nat with (Z.to_nat a+1)%nat. 2:{ replace (2*Z.to_nat a+1+1)%nat with ((Z.to_nat a+1)*2)%nat by lia. rewrite Nat.div_mul by lia. reflexivity. }
 lia.
Qed.
Lemma t1 k : (3<=k)%nat -> lin3e41_tow.LvD (lin3e257_measured.lowD k 3).
Proof. intro K. exact (lin3e255_tick.root_ok k (k+5) (k+6) 3 K). Qed.
Lemma t2 k : (3<=k)%nat -> (lin3e259_index.markerAt 2 (C k)<=C k)%nat ->
 lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) (lin3e259_index.markerAt 2 (C k)))
 = lin3e555_order.gainAt (lin3e41_tow.dlam (lin3e257_measured.lowD k 3)) (C k) (lin3e259_index.markerAt 2 (C k)) * lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0).
Proof. intros K L. exact (lin3e573_order.mass_mark (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) _ (t1 k K) L). Qed.
Lemma t3 k : lin3e573_order.capital (lin3e257_measured.lowD k 3) (contact k) = (lin3e27_geo.lam2-1)*contact k+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite mm2,mm3. reflexivity. Qed.
Lemma cap_div k a : (7<=k)%nat -> 0<=a -> Z.of_nat (C k)=2*a+1 -> (2^(16*a) | lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*contact k).
Proof.
 intros K A Cz. destruct (jz (C k) a A Cz) as (Jz & Le & Cj).
 pose proof (t2 k ltac:(lia) Le) as M. rewrite mm4,t3,mm2 in M. unfold lin3e555_order.gainAt in M. rewrite Cj in M.
 rewrite Z.add_comm,M. apply lam_div. exact A.
Qed.
Theorem contact_two_adic k : (7<=k)%nat -> (C k mod 2=1)%nat -> (2^(8*(Z.of_nat (C k)-1)) | 3*contact k+1192*4^Z.of_nat k+23).
Proof.
 intros K Odd. destruct (odd_window k K Odd) as (a & A2 & Ra & Cz). rewrite Cz. replace (8*(2*a+1-1)) with (16*a) by ring.
 pose proof (cap_div k a K ltac:(lia) Cz) as D1.
 destruct (kap_lin k (contact k) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=lin3e83_law.pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;lia. - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*contact k+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*contact k+1192*4^Z.of_nat k+23)=3*(255*(contact k-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply odd_rel;[lia|reflexivity]].
Qed.

(* ---- the two thin sets, for the real contact *)
Local Notation P k := (lin3e223_place.upperP k).
Lemma upper_u k : (3<=k)%nat -> 3*Z.of_nat (P k)=184*4^Z.of_nat k-40.
Proof. intro K. pose proof (lin3e38_k2.P_u k K) as Pu. unfold lin3e223_place.upperP,lin3e20_zone.Pnx. lia. Qed.
Lemma two_room k : (7<=k)%nat -> (C k mod 2=1)%nat -> 0<=8*(Z.of_nat (C k)-1)<=2*Z.of_nat (P k)+5.
Proof.
 intros K Odd. destruct (odd_window k K Odd) as (a & A2 & Ra & Cz). rewrite Cz.
 assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia.
Qed.
Theorem contact_below_far k : (7<=k)%nat -> (C k mod 2=1)%nat ->
 2^(8*(Z.of_nat (C k)-1))<=Z.abs (3*(15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k))+38400*4^Z.of_nat k+7860).
Proof.
 intros K Odd. pose proof (two_room k K Odd) as R. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
 apply (lin3xx0_root.below_far (8*(Z.of_nat (C k)-1)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (upper_u k ltac:(lia))|exact (contact_two_adic k K Odd)].
Qed.
Theorem contact_toll_far k : (7<=k)%nat -> (C k mod 2=1)%nat ->
 2^(8*(Z.of_nat (C k)-1))<=Z.abs (3*(lin3e227_upper.tollL (P k)-contact k)-640*4^Z.of_nat k-123).
Proof.
 intros K Odd. pose proof (two_room k K Odd) as R. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 apply (lin3xx0_root.toll_far (8*(Z.of_nat (C k)-1)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (upper_u k ltac:(lia))| |exact (contact_two_adic k K Odd)].
 unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia.
Qed.
(* in words: 15 A is never within W of 512 X, and the contact never within W' below the toll, once 3 W + 38400 4^k + 7860 (resp. 3 W' + 640 4^k + 123) is below 2^(8(C-1)) *)
Theorem contact_not_near k W : (7<=k)%nat -> (C k mod 2=1)%nat -> 0<=W -> 3*W+38400*4^Z.of_nat k+7860<2^(8*(Z.of_nat (C k)-1)) ->
 W<Z.abs (15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k)).
Proof.
 intros K Odd W0 H. pose proof (contact_below_far k K Odd) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (Z.abs (15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k)))) as [L|L];[exact L|exfalso]. lia.
Qed.
Theorem contact_not_toll k W : (7<=k)%nat -> (C k mod 2=1)%nat -> 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(8*(Z.of_nat (C k)-1)) ->
 contact k<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-contact k.
Proof.
 intros K Odd W0 H L. pose proof (contact_toll_far k K Odd) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-contact k)) as [M|M];[exact M|exfalso]. lia.
Qed.
