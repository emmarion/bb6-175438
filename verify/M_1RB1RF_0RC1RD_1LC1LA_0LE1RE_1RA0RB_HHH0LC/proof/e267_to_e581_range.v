(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import d40_to_r20_jumpc e17_to_f74_low e19_chain_to_chain e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e28_to_e272_landing
 e30_to_e40_chk e35_to_e36_word e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e503_to_e537_digit.
From L3 Require lin3e509_shift.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e267_law.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_wok lin3e38_lvl lin3e39_inst lin3e41_fin.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint target ka (j:nat) : Z :=
 match j with
 | O => 1280*(5*Z.of_N (lK ka)+2)
 | S i => 10*target ka i+40
 end.
Lemma sizes_grow ka i : (PL ka 2<=PL ka (S (S i)))%nat.
Proof.
 induction i as [|i IH];[apply Nat.le_refl|].
 rewrite (PL_S ka (S (S i))). unfold Pnx. lia.
Qed.
Lemma window_multiple ka h i :
 (3<=ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, 4^Z.of_nat (S (PL ka (S (S i))))=q*mZ h.
Proof.
 intros K H. unfold mZ.
 destruct (pow_divide ka K 4 (Z.of_nat (S h)) (Z.of_nat (S (PL ka (S (S i)))))
   ltac:(pose proof (sizes_grow ka i);lia)) as [q E]. exists q. exact E.
Qed.
Local Opaque PL AP c3z cT lK mZ.
Theorem small_target ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, yT ka (S i)=target ka i+q*mZ h.
Proof.
 intros K J H. induction i as [|i [q E]].
 - destruct (c3_form ka h K J) as [u U]. pose proof (land3_c3z ka K) as L.
   destruct (window_multiple ka h 0 K H) as [w W].
   change (4^Z.of_nat (S (PL ka 2))=w*mZ h) in W.
   exists (2*w-u). unfold yT. rewrite U. rewrite W in L.
   change (AP (PL ka 2)-(c3z ka-3)=2*(w*mZ h)+target ka 0) in L.
   rewrite Z.mul_sub_distr_r,<-Z.mul_assoc,(Z.mul_comm u). lia.
 - destruct (yT_next ka K (S i)) as [a B].
   destruct (window_multiple ka h i K H) as [w W].
   rewrite W,E in B. exists (10*q+w*a).
   rewrite B. cbn [target]. ring.
Qed.
Definition residue ka h i := cT ka (S i) mod mZ h.
Theorem small_residue ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, AP (PL ka (S (S i))) - (residue ka h i-3) = target ka i+q*mZ h.
Proof.
 intros K J H. destruct (small_target ka h i K J H) as [q E].
 unfold yT in E. unfold residue. pose proof (mZ_pos h).
 pose proof (Z.div_mod (cT ka (S i)) (mZ h) ltac:(lia)) as D.
 exists (q+cT ka (S i)/mZ h). rewrite Z.mul_add_distr_r,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e267_law.

Module lin3e267_landing.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc
 lin3e38_sz lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e39_inst lin3e40_w3 lin3e40_x lin3e40_w4 lin3e41_fin lin3e267_words lin3e267_law.
Local Open Scope N_scope. Local Open Scope Z_scope.
Section Fifth.
Variable ka:nat.
Hypothesis Hk : (3<=ka)%nat.
Let P5:=PL ka 4.
Let k:=(ka-3)%nat.
Let v:=p4 k.
Let h:=(ka+11)%nat.
Let HR5 : RegSz P5. Proof. exact (regPL ka 4 Hk). Qed.
Let scale5 : 4^Z.of_nat ka=64*Z.of_N v.
Proof.
 unfold v. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
 replace (Z.of_nat ka) with (3+Z.of_nat k) by (unfold k;lia).
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v5_ge : 1<=Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Definition c5h := residue ka h 2.
Lemma P5_u : 3*Z.of_nat P5=11776*4^Z.of_nat ka-2056.
Proof.
 pose proof (P4_u ka Hk).
 unfold P5. rewrite (PL_S ka 3). unfold Pnx. lia.
Qed.
Lemma P5_ka : (1024*ka+(4*2088+8)<=P5)%nat.
Proof. pose proof (P4_ka ka Hk). unfold P5. rewrite (PL_S ka 3). unfold Pnx. lia. Qed.
Lemma bound5 : (2*S h<=PbK ka)%nat.
Proof. unfold h,PbK,P0K,lK. pose proof (LpN_lin (ka-1)). lia. Qed.
Lemma c5h_m4 : c5h mod 4=3.
Proof. unfold c5h,residue. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 3). Qed.
Local Opaque PL AP residue.
Lemma land5 : exists w, AP P5 + 16 - (c5h-3) =
  Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))+w*mZ h.
Proof.
 destruct (small_residue ka h 2 Hk bound5 ltac:(unfold h;pose proof (P3_ka ka Hk);lia))
   as [w E]. exists w.
 pose proof (u5_Tv k) as A. fold v in A.
 pose proof (lK_Z ka ltac:(lia)) as D. rewrite scale5 in D.
 assert (B:target ka 2+16=Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))).
 { cbn [target]. lia. }
 rewrite <-B. unfold c5h,P5. clear - E. lia.
Qed.
Theorem wokG5_K : WokG (AP P5) ucf3A P5 h c5h = true.
Proof.
  pose proof P5_ka as HP5. pose proof P5_u as EP. pose proof scale5 as Eu. pose proof v5_ge as Hv.
  assert (Ek : h = (k + 14)%nat) by (unfold h, k; lia).
  destruct (u5_ok3 k) as (l1 & s1 & E1 & Hs1). destruct (u5_ok4 k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 13) + 1 = 268435456 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 13). change (p4 13) with 67108864%N. fold v. lia. }
  apply (WokG_word ucf3A P5 h c5h (u5 k) l1 s1 l2 s2); cbn [ucf3A uvi uvo ub map unfz]; try lia.
  - exact c5h_m4.
  - rewrite c5h_m4. change (uD ucf3A) with 16.
    destruct land5 as [W EW]. pose proof (Tv_ub (u5 k ++ [lin3k_phi.pA;pD;pB])) as HU. rewrite u5_len, <- Ek in HU.
    replace (AP P5 + 16 - (c5h - 3)) with (Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB])) + W * mZ h) by (revert EW; generalize (W * mZ h), (AP P5), c5h, (Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))); clear; intros; lia).
    rewrite Z_mod_plus_full, Z.mod_small; [apply N2Z.id|].
    assert (HU' : Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB])) + 4 <= Z.of_N (p4 (S h))) by (clear - HU h k;lia).
    rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. unfold mZ. clear - HU' h k;lia.
  - apply u5_NF.
  - rewrite u5_len. lia.
  - exact E1.
  - exact E2.
Qed.
End Fifth.
End lin3e267_landing.

Module lin3e267_small.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e15_cross lin3e39_inst lin3e267_law.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition shortDm ka h i :=
 Z.to_N ((-(4*target ka i+20)) mod 4^Z.of_nat (S (S h))).
Local Opaque PL AP cT target lin3b1_jump.LpN.
Theorem small_merge ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h)))=shortDm ka h i.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 rewrite (lin3e38_sz.AP_R P (regPL ka _ K)) in E.
 pose proof (pow4_L P) as U.
 destruct (window_multiple ka h i K H) as [q D]. fold P in D. rewrite D in U.
 assert (M:4^Z.of_nat (S (S h))=4*mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 unfold shortDm. rewrite M.
 replace (12*Z.of_nat P+16+4*c) with
    (-(4*target ka i+20)+(2*q-w)*(4*mZ h)).
 - rewrite Z_mod_plus_full. reflexivity.
 - replace ((2*q-w)*(4*mZ h)) with (8*(q*mZ h)-4*(w*mZ h)) by ring. lia.
Qed.
Theorem small_landing ka h i cl :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 WokG (AP P) cl P h c = WokG (target ka i) cl P h 3.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 assert (R:c mod 4=3) by (unfold c,residue;rewrite mod_mZ_4;exact (cT_mod4 ka K _)).
 unfold WokG. rewrite R. change (3 mod 4) with 3.
 replace (AP P+uD cl-(c-3)) with (target ka i+uD cl-(3-3)+w*mZ h) by lia.
 rewrite Z_mod_plus_full. reflexivity.
Qed.
End lin3e267_small.

Module lin3e267_merge.
Import lin3s7_blk lin3e19_can lin3e22_climb lin3e28_merge lin3e35_hcr lin3e37_winc lin3e38_sz lin3e38_lvl lin3e38_win lin3e267_words lin3e267_law
 lin3e267_small lin3e267_landing.
Local Open Scope N_scope. Local Open Scope Z_scope.
Section Merge5.
Variable ka:nat.
Hypothesis Hk : (3<=ka)%nat.
Let P5:=PL ka 4.
Let k:=(ka-3)%nat.
Let v:=p4 k.
Let h:=(ka+11)%nat.
Let HR5 : RegSz P5. Proof. exact (regPL ka 4 Hk). Qed.
Let scale5 : 4^Z.of_nat ka=64*Z.of_N v.
Proof.
 unfold v. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
 replace (Z.of_nat ka) with (3+Z.of_nat k) by (unfold k;lia).
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v5_ge : 1<=Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Local Opaque PL.
Theorem mwin5_K :
 mwin false P5 h h (shortDm ka h 2)=true.
Proof.
 pose proof (P5_ka ka Hk) as HP5. pose proof (P5_u ka Hk) as EP.
 fold P5 in HP5,EP. pose proof scale5 as Eu. pose proof v5_ge as Hv.
 assert (Ek:h=S (k+13)) by (unfold h,k;lia).
 pose proof (xm5_Tv k) as ETx. pose proof (shift5_Tv k) as ET4. fold v in ETx,ET4.
 assert (EMn:p4 (S (S h))=(4294967296*v)%N).
 { rewrite Ek,(pw3 k 13). change (p4 13) with 67108864%N. fold v. lia. }
 assert (Ejw:p4 h=(268435456*v)%N).
 { rewrite Ek,(pw k 13). change (p4 13) with 67108864%N. fold v. lia. }
 assert (EMz:4^Z.of_nat (S (S h))=4294967296*Z.of_N v).
 { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow,nat_N_Z in EMn.
   change (Z.of_N 4) with 4 in EMn. lia. }
 set (xm:=Tv (xm5 k)) in *.
 assert (Hxm:(3*xm=163840000*v+517340)%N) by exact ETx.
 assert (Edm: (-(4*target ka 2+20)) mod 4^Z.of_nat (S (S h))=4294967296*Z.of_N v-Z.of_N xm).
 { rewrite EMz.
   pose proof (lK_Z ka ltac:(lia)) as L. rewrite Eu in L.
   replace (-(4*target ka 2+20)) with
     (4294967296*Z.of_N v-Z.of_N xm+(-1)*(4294967296*Z.of_N v))
      by (cbn [target];clear - L Hxm;lia).
   rewrite Z_mod_plus_full. apply Z.mod_small. clear - Hxm Hv. lia. }
 unfold shortDm.
  rewrite Edm.
  assert (Edn : Z.to_N (4294967296 * Z.of_N v - Z.of_N xm) = (4294967296 * v - xm)%N) by (clear - v xm;lia).
  rewrite Edn.
  assert (HPv : Z.of_nat P5 <= 251222 * Z.of_N v) by (clear - EP ET4 Edm Ek Eu HP5 Hxm P5 h k v xm;lia).
  assert (G4 : (4 * N.of_nat (2 * P5 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; (clear - EMn EP ET4 ETx Edm Ek Eu HP5 Hxm P5 h k v xm;lia)).
  assert (Gd4 : ((4294967296 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (xm5 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(clear;lia)) as DM. rewrite Hm4 in DM.
    replace (4294967296 * v - xm)%N with ((1073741824 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (4294967296 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (4294967296 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (4294967296 * v - (4294967296 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (xm5 k) = S h) by (rewrite xm5_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P5) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (shift5 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (shift5 k) = (h + 1)%nat) by (rewrite shift5_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P5 h h _ (xm5 k) (shift5 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP5; lia) G4 Gd4 Gd0 Gx (xm5_NF k) Gl (xm5_ok k) Gs Glt G44
           (shift5_NF k) Gl4 (shift5_ok k)).
Qed.
End Merge5.
End lin3e267_merge.

Module lin3e267_class.
Import lin3e28_merge lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_reg lin3e40_w3 lin3e40_x lin3e40_w4
 lin3e41_tow lin3e41_fin lin3e267_law lin3e267_small lin3e267_landing lin3e267_merge.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition descriptor ka i cl h kc jc kk :=
 let P:=PL ka (S (S i)) in let D:=(12*Z.of_nat P+16)%Z in
 mkLd cl P h (residue ka h i) (lamT (S i)) (kapT ka (S i))
   (Z.of_N (RloG cl P)) ((4^Z.of_nat P-D)/4)%Z false h D kc jc kk.
Definition windows ka i cl h :=
 let P:=PL ka (S (S i)) in
 WokG (target ka i) cl P h 3=true /\ mwin false P h h (shortDm ka h i)=true.
Local Opaque PL lin3e9_unit.AP lin3e9_inv.mZ WokG mwin kapT lamT target shortDm cT.
Theorem valid_descriptor ka i cl h a b w :
 3<=ka -> 2*S h<=PbK ka -> h<=PL ka 2 -> ClsD cl -> windows ka i cl h ->
 LvD (descriptor ka i cl h a b w).
Proof.
 intros K J H [C D] [X Y].
 apply (lvg_PL cl ka (S (S i)) h (residue ka h i) (lamT (S i))
   (kapT ka (S i)) false h K (lamT_ge _) C D).
 - rewrite (small_landing ka h i cl K J H). exact X.
 - rewrite (small_merge ka h i K J H). exact Y.
Qed.
Theorem next_descriptor ka i cl h a b w cl' h' a' b' w' :
 3<=ka -> 2*S h'<=PbK ka ->
 ChD (descriptor ka i cl h a b w) (descriptor ka (S i) cl' h' a' b' w').
Proof.
 intros K J. unfold ChD. cbn [descriptor dP dlam dkap dc dh].
 split;[exact (PL_S ka (S (S i)))|].
 split;[exact (lamT_S (S i))|]. split.
 - rewrite <-kapLv_unf. exact (kapT_S ka (S i)).
 - unfold residue. rewrite kapT_S,lamT_S,kapLv_unf.
   exact (hresT ka h' (S i) K J).
Qed.
Definition d5K ka a b w := descriptor ka 2 ucf3A (ka+11) a b w.
Theorem windows5 ka : 3<=ka -> windows ka 2 ucf3A (ka+11).
Proof.
 intro K. split;[|exact (mwin5_K ka K)].
 rewrite <-(small_landing ka (ka+11) 2 ucf3A K (bound5 ka K)
    ltac:(pose proof (P3_ka ka K);lia)).
 exact (wokG5_K ka K).
Qed.
Theorem fifth_ok ka a b w : 3<=ka -> LvD (d5K ka a b w).
Proof.
 intro K. apply valid_descriptor;[exact K|exact (bound5 ka K)|pose proof (P3_ka ka K);lia
   |exact (clsX_D _ (or_intror (or_introl eq_refl)))|exact (windows5 ka K)].
Qed.
Theorem ch45_K ka a b w a' b' w' :
 3<=ka -> ChD (d4K ka a b w) (d5K ka a' b' w').
Proof.
 intro K. exact (next_descriptor ka 1 ucb3 (ka+9) a b w ucf3A (ka+11) a' b' w' K (bound5 ka K)).
Qed.
End lin3e267_class.

Module lin3e268_profile.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e267_class lin3e40_w4 lin3e39_ncfz lin3e35_kap.
Local Open Scope nat_scope.
Definition width ka z := ka+9+2*z.
Definition higher ka a b w z :=
 match z with
 | 0 => d4K ka a b w
 | 1 => d5K ka (ka+11) (ka+12) 3
 | _ => let h:=width ka z in descriptor ka (S z) ucb3 h h (S h) 3
 end.
Definition needs ka z :=
 let h:=width ka z in
 2*S h<=PbK ka /\ h<=PL ka 2 /\ windows ka (S z) ucb3 h.
Definition covered ka n := forall z, 2<=z<n -> needs ka z.
Local Opaque PL lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT windows.
Theorem higher_ok ka a b w z :
 3<=ka -> (2<=z -> needs ka z) -> LvD (higher ka a b w z).
Proof.
 intros K H. destruct z as [|[|z]].
 - exact (lvg4_K ka K).
 - exact (fifth_ok ka _ _ _ K).
 - destruct (H ltac:(lia)) as (U & L & W).
   exact (valid_descriptor ka _ _ _ _ _ _ K U L
     (lin3e40_x.clsX_D _ (or_introl eq_refl)) W).
Qed.
Local Opaque descriptor.
Theorem higher_adjacent ka a b w z :
 3<=ka -> (2<=S z -> needs ka (S z)) ->
 ChD (higher ka a b w z) (higher ka a b w (S z)).
Proof.
 intros K H. destruct z as [|[|z]].
 - apply ch45_K. exact K.
 - exact (next_descriptor ka 2 lin3e40_x.ucf3A (ka+11) (ka+11) (ka+12) 3
    ucb3 (width ka 2) (width ka 2) (S (width ka 2)) 3 K (proj1 (H (le_n _)))).
 - exact (next_descriptor ka (S (S (S z))) ucb3 (width ka (S (S z)))
     (width ka (S (S z))) (S (width ka (S (S z)))) 3
     ucb3 (width ka (S (S (S z)))) (width ka (S (S (S z))))
     (S (width ka (S (S (S z))))) 3 K (proj1 (H ltac:(lia)))).
Qed.
Lemma higher_size ka a b w z :
 dP (higher ka a b w z)=PL ka (3+z).
Proof. destruct z as [|[|z]];reflexivity. Qed.
End lin3e268_profile.

Module lin3e269_low.
Import lin3e9_inv lin3e35_kap lin3e267_law.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition shape (a d:Z) :=
 (a=1 /\ d=0) \/ (a=4 /\ d=8) \/ (a=4 /\ d=20) \/ (a=16 /\ d=80).
Theorem target_low ka i : (3<=i)%nat ->
 exists q r, target ka i=1024*q+r /\
   (r=344 \/ r=408 \/ r=24 \/ r=280 \/ r=792).
Proof.
 intro H. induction H as [|i H [q [r [E R]]]].
 - exists (1250*(5*Z.of_N (lK ka)+2)+4),344. cbn [target]. split;[ring|auto].
 - cbn [target]. rewrite E.
   destruct R as [-> | [-> | [-> | [-> | ->]]]].
   + exists (10*q+3),408. split;[ring|auto].
   + exists (10*q+4),24. split;[ring|auto].
   + exists (10*q),280. split;[ring|auto].
   + exists (10*q+2),792. split;[ring|auto].
   + exists (10*q+7),792. split;[ring|auto].
Qed.
Lemma target_suffix ka i : (3<=i)%nat ->
 exists q, target ka i=64*q+24.
Proof.
 intro H. destruct (target_low ka i H) as [q [r [U E]]].
 destruct E as [-> | [-> | [-> | [-> | ->]]]];
  [exists (16*q+5)|exists (16*q+6)|exists (16*q)|exists (16*q+4)|exists (16*q+12)];lia.
Qed.
Lemma width_div j h : (j<=h)%nat -> exists k, mZ h=k*mZ j.
Proof.
 intro H. unfold mZ. exists (4^(Z.of_nat (S h)-Z.of_nat (S j))).
 rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Definition clearance (x:Z) j :=
 forall n, x<n*mZ j -> x+4*Z.of_nat j+4<=n*mZ j.
Local Opaque target.
Lemma low_clear ka i a d j :
 (3<=i)%nat -> shape a d -> (1<=j<=56)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros I0 W [L U] n H.
 destruct (le_dec 4 j) as [J|J].
 - destruct (width_div 4 j J) as [k K]. change (mZ 4) with 1024 in K.
   rewrite K,Z.mul_assoc in H |- *.
   destruct (target_low ka i I0) as [q [r [B R]]].
   destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
    destruct R as [-> | [-> | [-> | [-> | ->]]]];lia.
 - destruct (target_suffix ka i I0) as [q E].
   assert (j=1%nat \/ j=2%nat \/ j=3%nat) by lia.
   destruct H0 as [-> | [-> | ->]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *];
    destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];lia.
Qed.
End lin3e269_low.

Module lin3e269_middle.
Import lin3e9_inv lin3e35_hcr lin3e267_law lin3e269_low.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition powZ (b:Z) (n:nat) := b^Z.of_nat n.
Lemma powZ_S b i : powZ b (S i)=b*powZ b i.
Proof. unfold powZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma powZ_plus b i j : powZ b (i+j)=powZ b i*powZ b j.
Proof. unfold powZ. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Theorem target_value ka i : (3<=ka)%nat ->
 9*target ka i+40=powZ 10 i*(19200*powZ 4 ka+3880).
Proof.
 intro K. induction i as [|i E].
 - change (powZ 10 0) with 1. unfold powZ. rewrite lK_Z by lia. cbn [target]. ring.
 - rewrite powZ_S. cbn [target]. lia.
Qed.
Lemma two_divides ka i k : (3<=ka)%nat -> (k<=i)%nat ->
 exists r, 9*target ka i+40=r*powZ 2 (k+3).
Proof.
 intros K L. rewrite target_value by exact K.
 assert (B:powZ 10 i=powZ 2 k*(powZ 5 k*powZ 10 (i-k))).
 { replace (powZ 10 i) with (powZ 10 (k+(i-k))) by (f_equal;lia).
   rewrite powZ_plus. unfold powZ. change 10 with (2*5) at 1.
   rewrite Z.pow_mul_l. ring. }
 exists (powZ 5 k*powZ 10 (i-k)*(2400*powZ 4 ka+485)).
 rewrite B,powZ_plus. change (powZ 2 3) with 8. ring.
Qed.
Lemma mod_two k j : (1<=k<=j)%nat ->
 exists r, mZ j=r*powZ 2 (k+3).
Proof.
 intro K. exists (powZ 2 (2*S j-(k+3))).
 rewrite <-powZ_plus. replace (2*S j-(k+3)+(k+3))%nat with (2*S j)%nat by lia.
 unfold mZ,powZ. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma middle_bound k : (8<=k)%nat ->
 9*(16*Z.of_nat k+84)+88<=powZ 2 (k+3).
Proof.
 intro K. induction K as [|k K IH].
 - change (powZ 2 (8+3)) with 2048. lia.
 - change (powZ 2 (S k+3)) with (powZ 2 (S (k+3))). rewrite powZ_S. lia.
Qed.
Lemma diff_large a d x v r :
 shape a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma middle_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j). assert (P:(8<=k /\ k<=i /\ k<=j /\ j<=4*k+20)%nat)
   by (unfold k;lia).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (diff_large a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
End lin3e269_middle.

Module lin3e269_suffix.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e40_w3 lin3e40_w4 lin3e269_low.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Definition safe (w:list ps) :=
 Tv w+4*N.of_nat (length w)+4<=4^N.of_nat (S (length w)).
Definition strong w s :=
 4^N.of_nat (S (length w)) <= 3*s+Tv w+4*N.of_nat (length w)+4.
Lemma safe_prepend x w s :
 nfz x=true -> safe (x::w) ->
 okGS w=Some (LpN (length w),s) -> strong w s ->
 exists t, okGS (x::w)=Some (LpN (length (x::w)),t) /\ strong (x::w) t.
Proof.
 unfold safe,strong. cbn [length Tv].
 rewrite (lin3s7_blk.pow4_S (S (length w))), LpN_S.
 intros F H E B. pose proof (pow4_Lp (length w)) as U.
 pose proof (LpN_pos (length w)) as L.
 destruct x;try discriminate F;cbn [tdg] in H |- *.
 all: first [pose proof (okGS_D _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_C _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_B _ _ _ E) as C; eexists;split;[exact C|lia]
            |pose proof (okGS_A _ _ _ E ltac:(lia)) as C; eexists;split;[exact C|lia]].
Qed.
Lemma clear_low X j :
 clearance (Z.of_N X) j -> safe (lowW X j).
Proof.
 intro C. unfold safe. rewrite lin3r20_jumpc.lowW_length.
 pose proof (Tv_lowW X j) as T.
 pose proof (mZ_pos j) as P.
 set (m:=mZ j) in *. set (x:=Z.of_N X) in *.
 pose proof (Z.div_mod x m ltac:(lia)) as D.
 pose proof (Z.mod_pos_bound x m P) as M.
 rewrite Z.mul_comm in D. specialize (C (x/m+1)%Z).
 fold m in C. rewrite Z.mul_add_distr_r in C. specialize (C ltac:(lia)).
 pose proof (f_equal Z.of_N T) as B.
 rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z in B.
 change (Z.of_N 4) with 4%Z in B.
 fold x in B. change (4^Z.of_nat (S j))%Z with m in B.
 assert (E:Z.of_N (4^N.of_nat (S j))=m).
 { rewrite N2Z.inj_pow,nat_N_Z. reflexivity. }
 lia.
Qed.
Lemma safe_word X h :
 (forall j, (1<=j<=h)%nat -> clearance (Z.of_N X) j) ->
 exists s, okGS (lowW X h)=Some (LpN h,s) /\ strong (lowW X h) s.
Proof.
 induction h as [|h IH];intro C.
 - exists 0. split;[reflexivity|apply N.le_refl].
 - destruct (IH ltac:(intros;apply C;lia)) as (s & E & B).
   pose proof (clear_low X (S h) (C (S h) ltac:(lia))) as H.
   pose proof (NF_lowW X (S h)) as F.
   replace (LpN h) with (LpN (length (lowW X h))) in E by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   replace (LpN (S h)) with (LpN (length (lowW X (S h)))) by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
   cbn [lowW] in F,H |- *. inversion F;subst.
   eapply safe_prepend;[eassumption|exact H|exact E|exact B].
Qed.
Lemma ordinary_tests w : NF w -> okS w=okGS w.
Proof.
 induction w as [|x w IH];intro F;[reflexivity|].
 inversion F;subst. cbn [okS okGS]. rewrite IH by assumption.
 destruct (okGS w) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
End lin3e269_suffix.

Module lin3e270_range.
Import lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e40_w3 lin3e41_fin lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition span ka i := (ka+2*i+7)%nat.
Definition sizeAt ka i := PL ka (S (S i)).
Definition room P h T :=
 (2*h+h+2<=P)%nat /\ 8*Z.of_nat P+11<=powZ 4 h /\
 24<=T /\ 4*T+20<powZ 4 h.
Local Opaque PL.
Theorem in_range ka i : (3<=ka)%nat ->
 room (sizeAt ka i) (span ka i) (target ka i).
Proof.
 intro K. unfold room. induction i as [|i IH].
 - pose proof (P3_ka ka K) as U. pose proof (P3_u ka K) as V.
   pose proof (lK_Z ka ltac:(lia)) as E.
   change (sizeAt ka 0) with (PL ka 2).
   unfold span. replace (ka+2*0+7)%nat with (ka+7)%nat by lia.
   rewrite powZ_plus. change (powZ 4 7) with 16384. unfold powZ. cbn [target]. lia.
 - change (sizeAt ka (S i)) with (PL ka (S (S (S i)))).
   rewrite (PL_S ka (S (S i))). fold (sizeAt ka i). unfold Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia).
   rewrite !powZ_S. cbn [target]. lia.
Qed.
Lemma powN h : Z.of_N (4^N.of_nat h)=powZ 4 h.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma room_nat P h T X :
 room P h T -> Z.of_N X=T ->
 (2*h+h+2<=P)%nat /\ (8*N.of_nat P+11<=4^N.of_nat h)%N /\
 (24<=X)%N /\ (4*X+20<4^N.of_nat h)%N.
Proof. intros (D & E & F & G) X0. pose proof (powN h). lia. Qed.
Lemma suffix_nat ka i X :
 (3<=i)%nat -> Z.of_N X=target ka i ->
 (X mod 4=0 /\ (X/4) mod 4=2)%N.
Proof.
 intros L E. destruct (target_suffix ka i L) as (q & R).
 assert (X=(8+(1+4*Z.to_N q)*16)%N) by lia.
 split.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   apply N.Div0.mod_mul.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   rewrite N.div_mul by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
End lin3e270_range.

Module lin3e510_bottom.
Import Arith List Lia NArith ZArith Bool Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_base
 lin3e503_back lin3e19_head lin3e22_climb lin3e28_cert lin3e509_shift ListNotations.
Local Open Scope N_scope.
Lemma improve u v w :
 okS v=okGS v -> okS w=okGS w ->
 more (okGS v) (okGS w) -> NF u -> okW (u++v) -> okW (u++w).
Proof.
 intros V W D F. replace u with (lowW (Tv u) (length u)) at 1 2 by (apply lowW_Tv;exact F).
 apply extend_ok;assumption.
Qed.
Lemma end_c v b : lastb b (v++[lin3k_phi.pA])=0%nat.
Proof. revert b. induction v as [|x v IH];intro b;[reflexivity|apply IH]. Qed.
Lemma swapped y h c :
 (2<=h)%nat -> y mod 256=189 -> y<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW a h) -> a+c+7<=M ->
 w3B c (lowW (y-1) h)=true.
Proof.
 intros H R B M a O V.
 pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite R in D.
 assert (D4:(y-1) mod 4=0) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));lia).
 assert (D16:(y-1) mod 16=12) by (symmetry;apply (N.mod_unique _ _ (16*(y/256)+11));(clear - D M R; lia)).
 destruct h as [|h];[(clear - H;lia)|].
 assert (A:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y-1) (S h)) with (pairOf (((y-1)/4^N.of_nat (S h)) mod 4)::lowW (y-1) h).
 rewrite N.div_small by (clear - A B D R; lia). change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y-1) h).
 assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y-1).
 { pose proof (Tv_lowW (y-1) h) as E. rewrite D4,N.add_0_r,N.mod_small in E by (clear - A B D E M R; lia). exact E. }
 assert (C:lastb 1 v=0%nat).
 { unfold v. replace h with (h-1+1)%nat at 1 by (clear - D H R; lia). rewrite lowW_app,(lowW_mod (y-1) 1).
   change (4^N.of_nat 2) with 16. rewrite D16. change (lowW 12 1) with [lin3k_phi.pA]. apply end_c. }
 pose proof (Tv_rp v 1%nat F ltac:(clear;lia)) as U.
 rewrite L,T,rpf_split,C in U.
 change (Tv (rpu 1 v++[pC])+2*(y-1)+4=4*4^N.of_nat (S h)) in U.
 set (u:=rpu 1 v) in *.
 assert (J:length u=h) by (unfold u;rewrite rpu_length;exact L).
 assert (G:NF u) by apply NF_rpu.
 assert (X:a=Tv (u++[pC])) by (unfold a;(clear - A B D M R U u; lia)).
 rewrite X in O,V. replace (S h) with (length (u++[pC])) in O by (rewrite length_app,J;cbn;(clear;lia)).
 rewrite lowW_Tv in O by (apply NF_app;split;[exact G|repeat constructor]).
 pose proof (improve u [pC] [pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) G O) as W.
 destruct (ok_complete _ W) as (l & s & E).
 change (okb (u++[pDp]) && (Tv (u++[pDp])+c+7<=?4^N.of_nat (S (length (u++[pDp]))))=true)%bool.
 rewrite (okS_okb _ _ _ E). cbn [andb]. apply N.leb_le.
 rewrite length_app,J. cbn [length]. rewrite Nat.add_1_r. fold M.
 rewrite Tv_app in V |- *. cbn [Tv length tdg] in V |- *. clear - M V u;lia.
Qed.
End lin3e510_bottom.

Module lin3e511_test.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e15_cross lin3e35_mwin lin3e503_base lin3e503_back lin3e22_climb lin3e509_shift
 lin3e28_merge lin3e510_bottom.
Local Open Scope N_scope.
Lemma extra_ok x h t :
 NF t -> more (okGS nil) (okGS t) -> okS t=okGS t ->
 Tv (lowW x h)=x -> okW (lowW x h) ->
 okb (lowW (4^N.of_nat (length t)*x+Tv t) (h+length t))=true.
Proof.
 intros F M A V O. set (u:=lowW x h) in *.
 assert (G:NF u) by apply NF_lowW.
 assert (B:okW (u++t)).
 { apply (improve u nil t eq_refl A M G). rewrite app_nil_r. exact O. }
 replace (4^N.of_nat (length t)*x+Tv t) with (Tv (u++t))
   by (rewrite lin3s7_blk.Tv_app,V;reflexivity).
 replace (h+length t)%nat with (length (u++t)) by
   (rewrite length_app;unfold u;rewrite lowW_length;reflexivity).
 rewrite lowW_Tv by (apply NF_app;auto).
 destruct (ok_complete _ B) as (l & s & E). exact (okS_okb _ _ _ E).
Qed.
Lemma upper_shift x h : 4*x+4<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 okb (lowW (4*x+4) (S h))=true /\ okb (lowW (4*(4*x+4)) (h+1))=true.
Proof.
 intros B M O. pose proof (N.div_mod x 256 ltac:(lia)).
 assert (V:Tv (lowW x h)=x).
 { pose proof (Tv_lowW x h) as A.
   assert (Z:x mod 4=0) by (symmetry;apply (N.mod_unique _ _ (64*(x/256)+32));(clear - H M;lia)).
   rewrite Z,N.add_0_r,N.mod_small in A;[exact A|rewrite Nat2N.inj_succ,N.pow_succ_r';(clear - B H M;lia)]. }
 split.
 - replace (S h) with (h+1)%nat by lia.
   exact (extra_ok x h [pC] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl V O).
 - pose proof (extra_ok x h [pC;pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl V O) as A.
   change (okb (lowW (16*x+16) (h+2))=true) in A.
   replace (4*(4*x+4)) with (16*x+16) by lia.
   destruct (ok_complete _ (retain_ok _ (h+2) (h+1) ltac:(lia) (okb_ok _ A))) as (l & s & E).
   exact (okS_okb _ _ _ E).
Qed.
Theorem merge_upper P k h x :
 (2<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+4<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+4))=true.
Proof.
 intros K D L B R O. destruct (upper_shift x h B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+4) in *. assert (A:0<v) by (unfold v;lia).
 assert (Z:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-1)*4) by (unfold v in *;(clear - B E M R W;lia)).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by lia;symmetry;apply N.mod_small;lia).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by lia.
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by (clear - B D E F K L M R W v;lia).
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;lia.
Qed.
End lin3e511_test.

Module lin3e538_unit.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e503_back lin3e510_bottom lin3e40_w3 lin3e269_suffix
 lin3e39_ncfz.
Local Open Scope N_scope.
Definition baseB := [pB].
Lemma split_B x h :
 (5<=h)%nat -> x<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++baseB /\ NF u /\ okW (u++baseB) /\ Tv ((pD::u)++baseB)=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/4) (h-1)).
 assert (E:lowW x h=u++baseB).
 { replace h with (h-1+1)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 1).
   change (4^N.of_nat 2)%N with 16. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++baseB).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (u++baseB)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 16 ltac:(clear;lia)). symmetry. apply (N.mod_unique _ _ (4*(x/16)+2));(clear - H H0 R;lia). }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';(clear - B H M R;lia)].
Qed.
Theorem next_landing P h c x :
 (5<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+0-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 WokG (AP P) ucb3 P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (split_B x h ltac:(lia) X M O) as (u & E & F & A & T).
 set (out:=[pB;pB]).
 assert (S0:okW (u++out)) by
   (apply (improve u baseB out eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ A) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 rewrite ordinary_tests in D by (apply NF_app;split;[exact F|repeat constructor]).
 rewrite ordinary_tests in G by (apply NF_app;split;[exact F|repeat constructor]).
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++baseB)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++baseB)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word ucb3 P h c (pD::u) _ _ _ _ (proj2 H) C _ J W (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+0-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++baseB)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold baseB,out in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+1)) as P1;pose proof (pow4_Lp (length u+2)) as P2;
   replace h with (S (length u+1)) in B by (clear - M W Y;lia);
   replace (length u+2)%nat with (S (length u+1)) in I by (clear;lia);rewrite LpN_S in I;(clear - B H I L M P1;lia).
Qed.
End lin3e538_unit.

Module lin3e538_merge.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e22_climb lin3e509_shift lin3e28_merge lin3e510_bottom
 lin3e511_test lin3e538_unit.
Local Open Scope N_scope.
Lemma next_shift x h :
 (5<=h)%nat -> 4*x+20<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 okb (lowW (4*x+20) (S h))=true /\ okb (lowW (4*(4*x+20)) (h+1))=true.
Proof.
 intros H B M O.
 destruct (split_B x h H ltac:(lia) M O) as (u & E & F & _ & T).
 set (t:=[lin3k_phi.pA;pC]).
 assert (NF0:NF (pD::u)) by (constructor;[reflexivity|exact F]).
 assert (NF1:NF ((pD::u)++t)) by (apply NF_app;split;[exact NF0|repeat constructor]).
 assert (V:okW ((pD::u)++t)).
 { rewrite E in O. apply (improve _ baseB t eq_refl eq_refl ltac:(vm_compute;split;congruence) NF0 O). }
 assert (J:length ((pD::u)++t)=S h).
 { pose proof (lowW_length x h) as A. rewrite E in A.
   rewrite length_app in A |- *. unfold baseB,t in *. cbn [length] in A |- *. lia. }
 assert (I:Tv ((pD::u)++t)=4*x+20).
 { rewrite lin3s7_blk.Tv_app in T |- *.
   change (4*Tv (pD::u)+8=x) in T.
   change (16*Tv (pD::u)+52=4*x+20). lia. }
 assert (Q:lowW (4*x+20) (S h)=(pD::u)++t).
 { rewrite <-I,<-J. apply lowW_Tv. exact NF1. }
 rewrite <-Q in V,I. split.
 - destruct (ok_complete _ V) as (l & s & A). exact (okS_okb _ _ _ A).
 - pose proof (extra_ok _ _ [pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl I V) as A.
   change (okb (lowW (4*(4*x+20)+0) (S h+1))=true) in A.
   rewrite N.add_0_r in A.
   destruct (ok_complete _ (retain_ok _ (S h+1) (h+1) ltac:(lia) (okb_ok _ A))) as (l & s & D).
   exact (okS_okb _ _ _ D).
Qed.
Theorem next_merge P k h x :
 (5<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+20<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+20))=true.
Proof.
 intros K D L B R O. destruct (next_shift x h ltac:(lia) B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+20) in *. assert (A:0<v) by (unfold v;lia).
 assert (Z:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-5)*4) by (unfold v in *;lia).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by (clear - A B D E F K L M R W Z v;lia);symmetry;apply N.mod_small;(clear - B E M R W v;lia)).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by (clear - B v;lia).
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by lia.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;lia.
Qed.
End lin3e538_merge.

Module lin3e581_range.
Import lin3e267_law lin3e269_middle lin3e270_range lin3e38_lvl lin3e20_zone lin3e40_w3 lin3e35_hcr.
Local Open Scope Z_scope.
Definition childN k i := (2*S (sizeAt k i)+2)%nat.
Definition childH k i := S (span k i).
Definition bill k i := 5*target k i+19.
Local Opaque PL.
Lemma bill_lower k i : (3<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=bill k i.
Proof.
 intro K. unfold bill,childN. induction i as [|i IH].
 - pose proof (P3_u k K). pose proof (lK_Z k ltac:(lia)).
   change (sizeAt k 0) with (PL k 2). cbn [target]. lia.
 - change (sizeAt k (S i)) with (Pnx (sizeAt k i)).
   unfold Pnx. cbn [target]. lia.
Qed.
Local Opaque target sizeAt.
Theorem bill_size k i y :
 (3<=k)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let n:=childN k i in
 (4<=h /\ 2*h+h+2<=n)%nat /\
 (1<=N.of_nat n /\ 8*N.of_nat n+7<=4^N.of_nat h /\
  4*N.of_nat n+7<=y /\ 8*y<4^N.of_nat (S h))%N.
Proof.
 intros K E h n. destruct (in_range k i K) as (A & B & C & D).
 pose proof (bill_lower k i K) as L. pose proof (powN h) as H.
 pose proof (powN (S h)) as J. unfold h,childH in H,J. rewrite !powZ_S in H,J. rewrite powZ_S in J.
 unfold bill in E,L. unfold h,n,childH,childN in *.
 assert (4<=S (span k i))%nat by (unfold span;lia).
 repeat split;lia.
Qed.
End lin3e581_range.
