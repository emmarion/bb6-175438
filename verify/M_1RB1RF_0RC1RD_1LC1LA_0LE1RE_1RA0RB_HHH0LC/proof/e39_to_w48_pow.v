(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e15_to_e17_bval e22_aend_to_aend e26_to_e34_link e27_to_e38_up
 e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e93_sweep e508_to_e510_size.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e39_inst.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e32_scal
 lin3e33_lean lin3e34_link lin3e35_kap lin3e35_hcr lin3e37_winc lin3e37_lean lin3e38_cyc lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e39_link lin3e39_sz
 lin3s7_blk Znumtheory.
Local Open Scope Z_scope.
Notation kapNL lam kap n :=
  (kapN lam kap (KR n) (lin3d25_window.UoN n + lin3s6_kd.KdC n) (OGc (S n) (KR n) true) (PEc (S n) (KR n) true)
       (psi (FE (2 * S n + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2))) (Z.of_nat (2 * n + 3))
       (psi (FO (2 * (2 * n + 3) + 3) tE) 0)
       (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * n + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * n + 3) + 3)))
       (Z.of_nat (debc (2 * n + 3)) + U16' n) (Z.of_N (LpN (2 * n + 4)))).
Definition kapLv (lam kap : Z) (n : nat) : Z := kapNL lam kap n.
Theorem kapLv_form lam kap n c' :
  kapLv lam kap n + (lamNext lam - 1) * c' = (4 * lam + 1) * (lam * muL lam + 1) * ((lam - 1) * (c' - 4 - CONL n) + 10 * kap).
Proof. unfold kapLv, CONL. apply kap_formG. Qed.
Theorem res_nextL lam kap n m c : 0 < m -> (kap + (lam - 1) * c) mod m = 0 ->
  (kapLv lam kap n + (lamNext lam - 1) * (4 + CONL n + 10 * c)) mod m = 0.
Proof. unfold kapLv, CONL. apply res_nextG. Qed.
Lemma pow4_div (x y : nat) : (x <= y)%nat -> exists t, 4 ^ Z.of_nat y = t * 4 ^ Z.of_nat x.
Proof. intro H. exists (4 ^ (Z.of_nat y - Z.of_nat x)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Section K.
Variables ka j : nat.
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hj : (2 * S j <= PbK ka)%nat.
Let P := PK ka.
Let m := mZ j.
Let Hm : m = 4 ^ Z.of_nat (S j). Proof. reflexivity. Qed.
Let HjP : (S j <= S P)%nat. Proof. unfold P, PK, PbK in *. lia. Qed.
Theorem hres2_J : (kap2K ka + (lam2 - 1) * c2z ka) mod m = 0.
Proof.
  pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
                (c2z ka)) as EF.
  fold (kap2K ka) in EF. pose proof (CON_K ka Hk) as EC. pose proof (P_u ka Hk) as EP. pose proof (lK_Z ka ltac:(lia)) as El.
  destruct (pow4_div (S j) (PK ka) ltac:(unfold PbK,PK in *; lia)) as [t E].
  rewrite <- Hm in E.
  assert (B : exists z, 2 ^ Z.of_nat (PbK ka) = z * m).
  { exists (2 ^ (Z.of_nat (PbK ka) - 2 * Z.of_nat (S j))). rewrite Hm.
    replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  destruct B as [z B]. apply Z.mod_divide; [pose proof (mZ_pos j); unfold m; lia|].
  exists (267911425 * (16320 * t + 10200 * z)).
  rewrite EF, EC. unfold c2z, crK. rewrite E, B. lia.
Qed.
End K.
Fixpoint lamT (i : nat) : Z := match i with O => lam2 | S i' => lamNext (lamT i') end.
Fixpoint kapT (ka i : nat) : Z := match i with O => kap2K ka | S i' => kapLv (lamT i') (kapT ka i') (PL ka (S i')) end.
(* The low price is an ordinary integer. On stepping to the next row
   the large term -64*4^P vanishes in every permitted window. Keep the
   short representative, shared by the landing and marker arguments. *)
Fixpoint cT (ka i : nat) : Z :=
  match i with
  | O => c2z ka
  | S j => 17 + 18 * Z.of_nat (PL ka (S j)) + 10 * cT ka j
  end.
Definition lam3 : Z := lamT 1.
Definition kap3K (ka : nat) : Z := kapT ka 1.
Lemma lam3_eq : lam3 = lamNext lam2. Proof. reflexivity. Qed.
Lemma kap3K_eq ka : kap3K ka = kapLv lam2 (kap2K ka) (Pnx (PK ka)). Proof. reflexivity. Qed.
Theorem res_tower ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat -> (kapT ka i + (lamT i - 1) * cT ka i) mod mZ j = 0.
Proof.
  intros Hk Hj. induction i as [|i IH]; [exact (hres2_J ka j Hk Hj)|].
  cbn [kapT lamT cT].
  pose proof (res_nextL _ _ (PL ka (S i)) _ _ (mZ_pos j) IH) as R.
  rewrite (CON_PL ka (S i) Hk) in R.
  assert (B : (S j <= PL ka (S i))%nat).
  { clear IH R. induction i as [|i I]; cbn [PL] in *; unfold Pnx,PK,PbK in *; lia. }
  destruct (pow4_div _ _ B) as [q E]. change (4 ^ Z.of_nat (S j)) with (mZ j) in E.
  rewrite E in R. apply Z.mod_divide in R; [|pose proof (mZ_pos j); lia].
  apply Z.mod_divide; [pose proof (mZ_pos j); lia|].
  destruct R as [w R]. exists (w + (lamNext (lamT i) - 1) * 64 * q). rewrite Z.mul_add_distr_r, <- R. ring.
Qed.
Lemma res_modc k l c mm : 0 < mm -> (k + (l - 1) * c) mod mm = 0 -> (k + (l - 1) * (c mod mm)) mod mm = 0.
Proof.
  intros Hm H.
  replace (c mod mm) with (c - mm * (c / mm)) by lia.
  replace (k + (l - 1) * (c - mm * (c / mm))) with (k + (l - 1) * c + (- (l - 1) * (c / mm)) * mm) by ring.
  rewrite Z_mod_plus_full. exact H.
Qed.
Lemma PL_mod4 ka i : exists t, Z.of_nat (PL ka (S i)) = 4 * t.
Proof. exists (Z.of_nat (PL ka i) + 2). cbn [PL]. unfold Pnx. lia. Qed.
Section Land.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Lemma lK_odd : exists t, Z.of_N (lK ka) = 4 * t + 1.
Proof. exists (Z.of_N (LpN (ka - 2))). unfold lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Theorem cT_mod4 i : cT ka i mod 4 = 3.
Proof.
  induction i as [|i IH].
  - cbn [cT]. unfold c2z. destruct lK_odd as [t Ht]. rewrite Ht.
    replace (Z.of_nat ka) with (1 + Z.of_nat (ka - 1)) by lia. rewrite Z.pow_add_r by lia.
    replace (- (397 * (4 ^ 1 * 4 ^ Z.of_nat (ka - 1)) + (4 * t + 1) + 8)) with (3 + (- 397 * 4 ^ Z.of_nat (ka - 1) - t - 3) * 4) by ring.
    rewrite Z_mod_plus_full. reflexivity.
  - cbn [cT]. destruct (PL_mod4 ka i) as [t E]. rewrite E. lia.
Qed.
End Land.
Theorem hres2_K ka : (3 <= ka)%nat -> (kap2K ka + (lam2 - 1) * c2K ka) mod mZ (ka + 5) = 0.
Proof.
  intro Hk. apply res_modc; [apply mZ_pos|]. apply (hres2_J ka (ka + 5) Hk). unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia.
Qed.
Lemma res_auto mm l k c r : 0 < mm -> (mm | l) -> (k + (l - 1) * c) mod mm = 0 -> (l * r + k) mod mm = c mod mm.
Proof.
  intros Hm [t Ht] H. apply Z.mod_divide in H; [|lia]. destruct H as [s Hs].
  replace (l * r + k) with (c + (t * r - t * c + s) * mm) by (subst l; lia). apply Z_mod_plus_full.
Qed.
End lin3e39_inst.

Module lin3e42_fast.
Import lin3e9_unit lin3e27_merge lin3e38_lvl lin3e104_cst.
Local Open Scope Z_scope.
Definition RegA := SzOK.
Lemma regA_PL ka i : (3<=ka)%nat -> RegA (PL ka i).
Proof. exact (szPL ka i). Qed.
Lemma pe_digit P : PEc (S P) (KR P) true mod 4=0.
Proof. unfold PEc. lia. Qed.
End lin3e42_fast.

Module lin3e41_tow.
Import lin3t_round lin3e9_inv lin3e20_zone lin3e27_geo lin3e34_tr lin3e15_ucls lin3e40_lvg lin3e39_inst.
Local Open Scope Z_scope.
Import lin3e15_inst lin3e38_lvl lin3e39_ncfz lin3e40_x.
(* The root is row zero. The remaining rows are indexed from the
   first child. Every field of the price law follows from these indices. *)
Record ldat : Type := mkLd { dLevel:nat; dRow:nat }.
Definition classAt i :=
 match i with O=>ucz3 lin3k_phi.pA | 2%nat=>ucf3A | _=>ucb3 end.
Definition span ka i := (ka+2*i+7)%nat.
Definition dcl d := match dRow d with O=>ucfz | S i=>classAt i end.
Definition dP d := PL (dLevel d) (S (dRow d)).
Definition dh d := match dRow d with O=>(dLevel d+5)%nat | S i=>span (dLevel d) i end.
Definition dc d := cT (dLevel d) (dRow d) mod mZ (dh d).
Definition dlam d := lamT (dRow d).
Definition dkap d := kapT (dLevel d) (dRow d).
Definition dlo d := Z.of_N (RloG (dcl d) (dP d)).
Definition dD0 d := 12*Z.of_nat (dP d)+16.
Definition dM d := (4^Z.of_nat (dP d)-dD0 d)/4.
Definition LvD d := LvG (dcl d) (dP d) (dh d) (dc d) (dlam d) (dlo d) (dM d) (dh d) (dD0 d).
Fixpoint zoneT (ds : list ldat) (ss : list lst) (zt : list lev) : list lev :=
  match ds, ss with
  | d :: ds', s :: t => lvOf (dP d) s :: zoneT ds' t zt
  | _, _ => zt
  end.
End lin3e41_tow.

Module lin3e255_tick.
Import lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e41_tow lin3e38_fin lin3e38_k2.
Local Open Scope nat_scope.
Definition root ka := mkLd ka 0.
Lemma root_ok ka : 3<=ka -> LvD (root ka).
Proof. intro K. exact (lvg2_K ka K). Qed.
End lin3e255_tick.

Module lin3e257_exit.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exitR l k r n :=
 ((muL l ^ Z.of_nat n * vL l k r / l ^ Z.of_nat n)-k)/(l-1).
Lemma exact_quotient a b c : b<>0 -> b*c=a -> a/b=c.
Proof. intros H <-. rewrite Z.mul_comm,Z.div_mul by assumption. reflexivity. Qed.
End lin3e257_exit.

Module lin3e276_trail.
Import lin3t_round lin3e9_unit lin3e34_tr.
Local Open Scope Z_scope.
Definition left_labels P rs r s n Bs :=
 map Z.of_N (rev Bs)=Z.of_N (6+3*s+n)::
 map (fun x=>KR P+6-3*x) (removelast (newL P r rs)).
End lin3e276_trail.

Module lin3e267_law.
Import lin3e35_hcr lin3e38_sz lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_wok lin3e38_lvl lin3e39_inst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint target ka (j:nat) : Z :=
 match j with
 | O => 1280*(5*Z.of_N (lK ka)+2)
 | S i => 10*target ka i+40
 end.
Lemma sizes_grow ka i : (PL ka 2<=PL ka (S (S i)))%nat.
Proof.
 induction i as [|i IH];[apply Nat.le_refl|].
 change (PL ka (S (S (S i)))) with (Pnx (PL ka (S (S i)))). unfold Pnx. lia.
Qed.
Lemma window_multiple ka h i :
 (3<=ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, 4^Z.of_nat (S (PL ka (S (S i))))=q*mZ h.
Proof.
 intros K H. unfold mZ.
 destruct (pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S (PL ka (S (S i)))))
   ltac:(pose proof (sizes_grow ka i);lia)) as [q E]. exists q. exact E.
Qed.
(* A price and the landing target differ only by the linear term
   from AP. The identity holds before the choice of any window. *)
Lemma target_exact ka i : (3<=ka)%nat ->
  3 * Z.of_nat (PL ka (S (S i))) + 9 + cT ka (S i) + target ka i = 0.
Proof.
  intro K. induction i as [|i IH].
  - cbn [target cT]. unfold lin3e38_k2.c2z.
    pose proof (lin3e38_k2.P_u ka K). pose proof (lK_Z ka ltac:(lia)). cbn [PL]. unfold Pnx. lia.
  - change (PL ka (S (S (S i)))) with (Pnx (PL ka (S (S i)))).
    change (cT ka (S (S i))) with (17 + 18 * Z.of_nat (PL ka (S (S i))) + 10 * cT ka (S i)).
    cbn [target]. unfold Pnx. lia.
Qed.
Definition residue ka h i := cT ka (S i) mod mZ h.
Local Opaque PL AP cT lK mZ.
Theorem target_read ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 exists q, 3*Z.of_nat P+9+c+target ka i=mZ h*q.
Proof.
  intros K _ _ P c. pose proof (target_exact ka i K) as E. fold P in E.
  exists (-(cT ka (S i) / mZ h)). unfold c, residue. pose proof (mZ_pos h). lia.
Qed.
Theorem small_residue ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, AP (PL ka (S (S i))) - (residue ka h i-3) = target ka i+q*mZ h.
Proof.
  intros K J H. destruct (target_read ka h i K J H) as [q E].
  destruct (window_multiple ka h i K H) as [v V].
  rewrite (lin3e38_sz.AP_R _ (regPL _ _ K)).
  pose proof (pow4_L (PL ka (S (S i)))) as Pow. rewrite V in Pow.
  exists (2*v-q). rewrite Z.mul_sub_distr_r, <-Z.mul_assoc, (Z.mul_comm q). lia.
Qed.
End lin3e267_law.

Module lin3e40_w3.
Import lin3k_phi lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e38_sz
 lin3e38_k2 lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst.
Local Open Scope N_scope.
Section K3w.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P3 := PL ka 2.
Local Open Scope Z_scope.
Lemma P3_u : 3 * Z.of_nat P3 = 736 * 4 ^ Z.of_nat ka - 136.
Proof. pose proof (lin3e38_k2.P_u ka Hk) as E. unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma P3_ka : (64 * ka + 520 <= P3)%nat.
Proof. pose proof (P_ka ka Hk). unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
End K3w.
End lin3e40_w3.

Module lin3e40_w4.
Import lin3s7_blk lin3e267_law lin3k_phi lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc
 lin3e38_sz lin3e27_geo lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_lvg lin3e40_reg lin3e40_w3 lin3e40_x.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Lemma lamT_ge : forall i, 2 <= lamT i.
Proof. induction i as [|i IH]; [unfold lamT, lam2; lia|]. change (lamT (S i)) with (lamNext (lamT i)). apply lamNext_ge. exact IH. Qed.
End lin3e40_w4.

Module lin3e40_l3.
Import lin3k_phi lin3e9_inv lin3e27_geo lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst lin3e40_lvg lin3e40_reg
 lin3e40_w3.
Local Open Scope Z_scope.
Lemma ClsOb_cz3 : ClsOb (ucz3 lin3k_phi.pA).
Proof. split; [vm_compute; reflexivity|]. split; [apply ucz3_run; left; reflexivity|]. vm_compute. discriminate. Qed.
Lemma uD_cz3 : 0 <= uD (ucz3 lin3k_phi.pA) <= 1000.
Proof. vm_compute. split; discriminate. Qed.
Lemma lam3_ge : 2 <= lam3.
Proof. rewrite lam3_eq. apply lamNext_ge. unfold lam2. lia. Qed.
End lin3e40_l3.

Module lin3e41_fin.
Import lin3k_phi lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e40_lvg lin3e39_inst lin3e38_lvl lin3e39_ncfz lin3e40_l3 lin3e40_w4
 lin3e41_tow.
Local Open Scope Z_scope.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma PL_S ka i : PL ka (S i) = Pnx (PL ka i). Proof. reflexivity. Qed.
Lemma Hj9 ka : (3 <= ka)%nat -> (2 * S (ka + 9) <= PbK ka)%nat.
Proof. intro Hk. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Definition d3K ka := mkLd ka 1.
Definition d4K ka := mkLd ka 2.
End lin3e41_fin.

Module lin3e579_speed.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition speed i := (8*2^i)%nat.
Lemma scale_fours i : (4^Z.of_nat (speed i) | lamT i).
Proof.
 induction i as [|i IH].
 - exists 1042441. reflexivity.
 - rewrite lamT_S. destruct IH as [q Q].
   replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
   rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   exists ((q*muL (lamT i))^2). unfold lamNext. rewrite Q. ring.
Qed.
Lemma lam_four i : (4 | lamT i).
Proof.
 refine (Z.divide_trans 4 _ _ _ (scale_fours i)).
 assert (H:(1<=speed i)%nat) by (pose proof (Nat.pow_nonzero 2 i ltac:(lia));unfold speed;lia).
 replace (speed i) with (S (speed i-1)) at 1 by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply Z.divide_factor_l.
Qed.
Lemma scale_age i t h :
 (S h<=speed i*t)%nat -> (mZ h | lamT i^Z.of_nat t).
Proof.
 intro H. destruct (scale_fours i) as [q E].
 rewrite E,Z.pow_mul_l,<-Z.pow_mul_r,<-Nat2Z.inj_mul by lia.
 apply Z.divide_mul_r. unfold mZ. apply lin3e35_wok.pow_divide. lia.
Qed.
End lin3e579_speed.

Module lin3e504_age.
Import Znumtheory Zpow_facts lin3e9_inv lin3e27_geo lin3e38_k2 lin3e39_inst.
Local Open Scope Z_scope.
Definition aged ka j x :=
 Nat.iter j (fun r=>muL lam2*r+4*kap2K ka) x.
Lemma age_law l k x : vL l k (muL l*x+4*k)=muL l*vL l k x.
Proof. unfold vL,muL. ring. Qed.
Lemma aged_mass ka j x :
 vL lam2 (kap2K ka) (aged ka j x) = muL lam2 ^ Z.of_nat j * vL lam2 (kap2K ka) x.
Proof.
 induction j as [|j IH];[change (vL lam2 (kap2K ka) x = 1 * vL lam2 (kap2K ka) x);ring|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (aged ka (S j) x) with (muL lam2*aged ka j x+4*kap2K ka) by reflexivity.
 rewrite <-Z.mul_assoc,<-IH. apply age_law.
Qed.
End lin3e504_age.

Module lin3e269_low.
Import lin3e9_inv lin3e35_kap lin3e267_law lin3s7_blk.
Export e508_to_e510_size.lin3e508_dist.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition landing_bias i := (if Nat.eqb i 2 then 16 else 0)%N.
Lemma width_div j h : (j<=h)%nat -> (mZ j | mZ h).
Proof. intro H. rewrite !mZ_p4. apply p4_div. lia. Qed.
(* One table covers the transient residues and all three reads. *)
Definition tail4096 i := nth i [1792;1576;3512;2392;3480;2072;280;2840;3864] 1816.
Definition small_gaps x :=
 x mod 16+8<=16 /\ x mod 64+12<=64 /\ x mod 256+16<=256 /\
 x mod 1024+20<=1024 /\ x mod 4096+(4*56+4)<=4096.
Lemma residue_table i :
 let r:=tail4096 i in
 (10*r+40) mod 4096=tail4096 (S i) /\
 small_gaps (r+Z.of_N (landing_bias i)) /\
 small_gaps (5*r+24) /\ small_gaps (-10*r-40) /\
 lin3e531_head.price_end (Z.to_N ((5*r+20) mod 64)).
Proof.
 do 10 (destruct i as [|i];[vm_compute;repeat split;try discriminate;tauto|]).
 vm_compute;repeat split;try discriminate;tauto.
Qed.
Lemma target_tail k i : (3<=k)%nat ->
 exists q, target k i=4096*q+tail4096 i.
Proof.
 intro K. induction i as [|i [q E]].
 - assert (A:exists z,Z.of_N (lK k)=16*z+5).
   { unfold lK. replace (k-1)%nat with (S (S (k-3))) by lia.
     exists (Z.of_N (lin3b1_jump.LpN (k-3))). rewrite !LpN_S. lia. }
   destruct A as [z A]. exists (25*z+8). change (tail4096 0) with 1792.
   cbn [target]. rewrite A. ring.
 - set (x:=10*tail4096 i+40). exists (10*q+x/4096).
   pose proof (Z.div_mod x 4096 ltac:(lia)) as D.
   unfold x in *. rewrite (proj1 (residue_table i)) in D. cbn [target]. lia.
Qed.
(* The first four bounds pay for one to four digits. At five or
   more digits, a gap of 4*56+4 at modulus 4096 suffices up to 56. *)
Lemma through56 x q r j :
 x=4096*q+r -> small_gaps r -> (1<=j<=56)%nat -> clearance x j.
Proof.
 intros E G [L U] n H. unfold small_gaps in G.
 destruct (le_dec 5 j) as [J|J].
 - destruct (width_div 5 j J) as [b B]. change (mZ 5) with 4096 in B.
   rewrite B,Z.mul_assoc in H |- *. lia.
 - assert (j=1%nat \/ j=2%nat \/ j=3%nat \/ j=4%nat) by lia.
   destruct H0 as [-> | [-> | [-> | ->]]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *|change (mZ 4) with 1024 in *];lia.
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
 9*(16*Z.of_nat k+84)+104<=powZ 2 (k+3).
Proof.
 intro K. induction K as [|k K IH].
 - change (powZ 2 (8+3)) with 2048. lia.
 - change (powZ 2 (S k+3)) with (powZ 2 (S (k+3))). rewrite powZ_S. lia.
Qed.
End lin3e269_middle.

Module lin3e270_range.
Import lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e40_w3 lin3e41_fin lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation span := lin3e41_tow.span.
Definition sizeAt ka i := PL ka (S (S i)).
Definition room P h T :=
 (2*h+h+2<=P)%nat /\ 8*Z.of_nat P+11<=powZ 4 h /\
 24<=T /\ 4*T+20<powZ 4 h.
Local Opaque PL.
Theorem target_bounds ka i : (3<=ka)%nat ->
 room (sizeAt ka i) (span ka i) (target ka i) /\
 (3*span ka i+4<=sizeAt ka i)%nat /\ 3*Z.of_nat (sizeAt ka i)<=target ka i.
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
Lemma in_range ka i : (3<=ka)%nat -> room (sizeAt ka i) (span ka i) (target ka i).
Proof. intro K. exact (proj1 (target_bounds ka i K)). Qed.
Lemma powN h : Z.of_N (4^N.of_nat h)=powZ 4 h.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma room_nat P h T X :
 room P h T -> Z.of_N X=T ->
 (2*h+h+2<=P)%nat /\ (8*N.of_nat P+11<=4^N.of_nat h)%N /\
 (24<=X)%N /\ (4*X+20<4^N.of_nat h)%N.
Proof. intros (D & E & F & G) X0. pose proof (powN h). lia. Qed.
End lin3e270_range.

Module lin3e269_high.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma powZ_pos b i : 0<b -> 0<powZ b i.
Proof. intro H. apply Z.pow_pos_nonneg;lia. Qed.
Lemma powZ_p4 n : powZ 4 n=p4 n. Proof. rewrite p4_eq. reflexivity. Qed.
Lemma scaled lo hi a x : lo<=a<=hi -> 0<=x -> lo*x<=a*x<=hi*x.
Proof. intros [A B] X. split;apply Z.mul_le_mono_nonneg_r;assumption. Qed.
Lemma wide_base i :
 62080*powZ 10 i+104+36*(4*Z.of_nat i+22)<=powZ 4 (2*i+13).
Proof.
 induction i as [|i E].
 - change (62976<=67108864). lia.
 - replace (2*S i+13)%nat with (S (S (2*i+13))) by lia.
   rewrite !powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma wide_bound i j : (4*i+20<j)%nat ->
 62080*powZ 10 i+104+36*(Z.of_nat j+1)<=powZ 4 (j-(2*i+8)).
Proof.
 intro H. induction H as [|j H E].
 - replace (S (4*i+20)-(2*i+8))%nat with (2*i+13)%nat by lia.
   pose proof (wide_base i). lia.
 - replace (S j-(2*i+8))%nat with (S (j-(2*i+8))) by lia.
   rewrite powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
(* The landing and the two price reads are a*T+d+g*w. *)
Definition read_at i (a d g:Z) :=
 (a=1 /\ d=Z.of_N (landing_bias i) /\ g=1) \/
 (a=5 /\ d=24 /\ g=1) \/ (a= -10 /\ d= -40 /\ g= -2).
Definition offsets (a d:Z) := -10<=a<=16 /\ -88<=9*d-40*a<=104 /\ ~(3|a).
Lemma read_offsets i a d g : read_at i a d g -> offsets a d /\ -2<=g<=16.
Proof.
 unfold read_at,landing_bias,offsets. intros [[-> [-> ->]]|[[-> [-> ->]]|[-> [-> ->]]]];
   try destruct (Nat.eqb i 2);repeat split;try lia;intros [q Q];lia.
Qed.
Lemma offset_mod i a d w : ~(3|a) -> ~(9 | a*(3880*powZ 10 i-40)+9*d+9*w).
Proof.
 assert (T:exists z, powZ 10 i=9*z+1).
 { induction i as [|i [z E]];[exists 0;reflexivity|]. rewrite powZ_S,E. exists (10*z+1). ring. }
 destruct T as [z Z0]. intros A [y Y]. apply A. rewrite Z0 in Y.
 exists (a-(y-d-w-3880*z*a-426*a)). lia.
Qed.
Local Opaque target powZ.
(* At scale e only the residue w of the shift y is needed.
   This includes the unshifted word and both phases of a wave. *)
Lemma wide_gap ka i a d j e y w :
 (3<=ka)%nat -> offsets a d -> (e<=ka /\ e<=S j)%nat -> (p4 e | y-w) ->
 62080*powZ 10 i+104+9*Z.abs w+36*(Z.of_nat j+1)<=p4 e ->
 clearance (a*target ka i+d+y) j.
Proof.
 intros K (A & D & A3) [U V] [b B] Q.
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (scaled _ _ _ _ A (Z.lt_le_incl _ _ P)) as R.
 apply (gap_core _ _ 9 (a*(3880*powZ 10 i-40)+9*d+9*w) (p4 e)).
 - lia.
 - apply quad_pos.
 - rewrite mZ_p4. exact (p4_div _ _ V).
 - exists (19200*a*powZ 10 i*p4 (ka-e)+9*b).
   replace (9*(a*target ka i+d+y)-(a*(3880*powZ 10 i-40)+9*d+9*w))
     with (a*(9*target ka i+40-3880*powZ 10 i)+9*(y-w)) by ring.
   rewrite (target_value ka i K),B,powZ_p4,(p4_split e ka U). ring.
 - right. exact (offset_mod i a d w A3).
 - lia.
 - lia.
Qed.
Theorem above_low ka i a d j :
 (3<=ka)%nat -> offsets a d -> (56<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K A [L U]. destruct (le_dec j (4*i+20)) as [J|J].
 - destruct A as (_ & D & A3). set (k:=Nat.min i j).
   destruct (two_divides ka i k K ltac:(lia)) as [s E].
   pose proof (middle_bound k ltac:(lia)) as M.
   apply (gap_core _ _ 9 (9*d-40*a) (powZ 2 (k+3))).
   + lia.
   + lia.
   + exact (mod_two k j ltac:(lia)).
   + exists (a*s). replace (9*(a*target ka i+d)-(9*d-40*a)) with (a*(9*target ka i+40)) by ring.
     rewrite E. ring.
   + right. intros [y Y]. apply A3. exists (3*(d-y)-13*a). lia.
   + lia.
   + lia.
 - pose proof (wide_bound i j ltac:(lia)) as Q. rewrite powZ_p4 in Q.
   rewrite <-(Z.add_0_r (a*target ka i+d)).
   apply (wide_gap ka i a d j (j-(2*i+8)) 0 0 K A ltac:(lia) (Z.divide_0_r _)). lia.
Qed.
Theorem all_clear k i a d g j :
 (3<=k)%nat -> read_at i a d g -> (1<=j<=k+2*i+8)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K W H. destruct (le_dec j 56).
 - destruct (target_tail k i K) as [q Q].
   destruct (residue_table i) as (_ & A & B & C & _).
   destruct W as [[-> [-> _]]|[[-> [-> _]]|[-> [-> _]]]].
   + refine (through56 _ q _ j _ A ltac:(lia));lia.
   + refine (through56 _ (5*q) _ j _ B ltac:(lia));lia.
   + refine (through56 _ (-10*q) _ j _ C ltac:(lia));lia.
 - exact (above_low k i a d j K (proj1 (read_offsets i a d g W)) ltac:(lia)).
Qed.
End lin3e269_high.

Module lin3e267_class.
Import lin3e28_merge lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_reg lin3e40_w3 lin3e40_x lin3e40_w4
 lin3e41_tow lin3e41_fin.
Import lin3e9_unit lin3e267_law.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition descriptor ka i := mkLd ka (S i).
Definition windows ka i cl h c :=
 let P:=PL ka (S (S i)) in
 WokG (AP P) cl P h c=true /\
 mwin false P h h (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Local Opaque PL WokG mwin kapT lamT.
(* Marker tests can use a larger window than the row's own residue. *)
Theorem valid_window ka i cl h c :
 3<=ka -> In cl (lin3e15_inst.ucz3 lin3k_phi.pA::clsX) -> windows ka i cl h c ->
 let P:=PL ka (S (S i)) in let D:=(12*Z.of_nat P+16)%Z in
 lin3e40_lvg.LvG cl P h c (lamT (S i)) (Z.of_N (RloG cl P)) ((4^Z.of_nat P-D)/4)%Z h D.
Proof.
 intros K Cl [X Y]. assert (CD:lin3e40_lvg.ClsOb cl /\ (0<=uD cl<=1000)%Z).
 { destruct Cl as [<-|L].
   - exact (conj lin3e40_l3.ClsOb_cz3 lin3e40_l3.uD_cz3).
   - exact (clsX_D _ L). }
 destruct CD as [C D].
 exact (LvG_R _ (regPL ka (S (S i)) K) cl h c (lamT (S i)) h (lamT_ge _) C D X Y).
Qed.
End lin3e267_class.

Module lin3e316_wide.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e15_ucls lin3e15_cross lin3e40_lvg lin3e38_sz lin3e38_lvk lin3e40_l3 lin3e40_w3.
Local Open Scope Z_scope.
Definition wide d :=
 RegSz (dP d) /\ 0<=uD (dcl d)<=1000 /\
 WokG (AP (dP d)) (dcl d) (dP d) (dh d) (dc d)=true.
Lemma wide_bounds P :
 RegSz P ->
 4^Z.of_nat P<=AP P /\
 AP P+1000<2*4^Z.of_nat (S P) /\
 4100<=KR P+4-3*AP P.
Proof.
 intro R. pose proof (proj1 R) as H. pose proof (L_A P R).
 pose proof (lin3e38_sz.A_big P R). pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 rewrite (KR_R P R),(AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wide_properties d :
 LvD d -> wide d ->
 let P:=dP d in
 dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros L (R & U & W) P.
 destruct L as (_ & _ & Cl & LO & _ & _ & _ & _ & _ & A & B & _).
 destruct (wide_bounds P R) as (Y & Z0 & F).
 fold P in A,B.
 split;[lia|]. split;[|intros;lia].
 apply LandOb_W;[exact W|exact LO|].
 intros r [H T]. unfold dlo in H. fold P in H. split;[exact H|].
 unfold RloG in H. lia.
Qed.
End lin3e316_wide.

Module lin3e722_gap.
Import Individual62 lin3e9_unit lin3e20_zone lin3e27_merge lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma og_digit P : RegA P -> (P mod 4=0)%nat ->
 OGc (S P) (KR P) true mod 4=2.
Proof.
 intros R D. pose proof (pe_digit P). pose proof (lin3e39_sz.OGPE_R _ (proj1 R)).
 apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D. lia.
Qed.
Lemma paid_space P : (128<=P)%nat ->
 4096*(p4 P*p4 P)<=p4 (Pnx P).
Proof.
 intro L. rewrite !p4_eq. change 4096 with (4^6).
 rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold Pnx;lia.
Qed.
End lin3e722_gap.
