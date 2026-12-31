(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle d25_to_s5_absorb e27_to_e38_up e108_to_xv8_fall e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e16_child lin3e93_sweep e508_to_e510_size lin3e27_geo.
Unset Lia Cache. Unset Nia Cache.

Module lin3e39_inst.
Import lin3e16_child lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e35_kap
 lin3e35_hcr lin3e37_lean lin3e38_cyc lin3e38_k2 lin3e38_lvl lin3e39_link lin3e39_sz lin3s7_blk.
Local Open Scope Z_scope.
Notation kapNL lam kap n :=
  (kapN lam kap (KR n) (lin3d27_death.tollL n) (OGc (S n) (KR n)) (PEc (S n) (KR n))
       (psi (FE (2 * S n + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2))) (Z.of_nat (2 * n + 3))
       (psi (FO (2 * (2 * n + 3) + 3) tE) 0)
       (Z.of_nat (cQ (2 * (2 * n + 3) + 3)))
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
Lemma pe_digit P : PEc (S P) (KR P) mod 4=0.
Proof. unfold PEc. lia. Qed.
End lin3e42_fast.

Module lin3e41_tow.
Import lin3e9_inv lin3e40_lvg lin3e39_inst lin3e38_lvl.
Local Open Scope Z_scope.
(* A row is its size, the digits and the class of its prices, and the
   factor and the offset of one visit. The table lists the rows from the root on. *)
Record ldat : Type := Entry { dP:nat; dh:nat; dc:Z; dlam:Z; dkap:Z }.
Definition span ka i := (2*i+(ka+5))%nat.
Definition mkLd ka i := Entry (PL ka (S i)) (span ka i) (cT ka i mod mZ (span ka i)) (lamT i) (kapT ka i).
Definition dlo d := 9*Z.of_nat (dP d)+111.
Definition dD0 d := 12*Z.of_nat (dP d)+16.
Definition dM d := (4^Z.of_nat (dP d)-dD0 d)/4.
Definition LvD d := LvG (dP d) (dh d) (dc d) (dlam d) (dlo d) (dM d).
End lin3e41_tow.

Module lin3e257_exit.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exitR l k r n :=
 ((muL l ^ Z.of_nat n * vL l k r / l ^ Z.of_nat n)-k)/(l-1).
Lemma exact_quotient a b c : b<>0 -> b*c=a -> a/b=c.
Proof. intros H <-. rewrite Z.mul_comm,Z.div_mul by assumption. reflexivity. Qed.
End lin3e257_exit.

Module lin3e276_trail.
Import lin3e9_unit lin3e34_tr.
Local Open Scope Z_scope.
Definition left_labels P rs r s n Bs :=
 map Z.of_N (rev Bs)=Z.of_N (6+3*s+n)::
 map (fun x=>KR P+6-3*x) (removelast (newL P r rs)).
End lin3e276_trail.

Module lin3e267_law.
Import lin3e35_hcr lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_wok lin3e38_lvl lin3e39_inst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint target ka (j:nat) : Z :=
 match j with
 | O => 640*Z.of_N (lK ka)+252
 | S i => 10*target ka i+40
 end.
Lemma sizes_grow ka i : (PL ka 1<=PL ka (S i))%nat.
Proof.
 induction i as [|i IH];[apply Nat.le_refl|].
 change (PL ka (S (S i))) with (Pnx (PL ka (S i))). unfold Pnx. lia.
Qed.
Lemma window_multiple ka h i :
 (h<=PL ka 1)%nat ->
 exists q, 4^Z.of_nat (S (PL ka (S i)))=q*mZ h.
Proof.
 intros H. unfold mZ.
 destruct (pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S (PL ka (S i))))
   ltac:(pose proof (sizes_grow ka i);lia)) as [q E]. exists q. exact E.
Qed.
(* A price and the landing target differ only by the linear term
   from AP. The identity holds before the choice of any window. *)
Lemma target_exact ka i : (3<=ka)%nat ->
  3 * Z.of_nat (PL ka (S i)) + 9 + cT ka i + target ka i = 0.
Proof.
  intro K. induction i as [|i IH].
  - cbn [target cT]. unfold lin3e38_k2.c2z.
    pose proof (lin3e38_k2.P_u ka K). pose proof (lK_Z ka ltac:(lia)). cbn [PL]. unfold Pnx. lia.
  - change (PL ka (S (S i))) with (Pnx (PL ka (S i))).
    change (cT ka (S i)) with (17 + 18 * Z.of_nat (PL ka (S i)) + 10 * cT ka i).
    cbn [target]. unfold Pnx. lia.
Qed.
Definition residue ka h i := cT ka i mod mZ h.
Local Opaque PL AP cT lK mZ.
Theorem target_read ka h i :
 (3<=ka)%nat ->
 let P:=PL ka (S i) in let c:=residue ka h i in
 exists q, 3*Z.of_nat P+9+c+target ka i=mZ h*q.
Proof.
  intros K P c. pose proof (target_exact ka i K) as E. fold P in E.
  exists (-(cT ka i / mZ h)). unfold c, residue. pose proof (mZ_pos h). lia.
Qed.
Theorem small_residue ka h i :
 (3<=ka)%nat -> (h<=PL ka 1)%nat ->
 exists q, AP (PL ka (S i)) - (residue ka h i-3) = target ka i+q*mZ h.
Proof.
  intros K H. destruct (target_read ka h i K) as [q E].
  destruct (window_multiple ka h i H) as [v V].
  rewrite (lin3e38_sz.AP_R _ (regPL _ _ K)).
  pose proof (pow4_L (PL ka (S i))) as Pow. rewrite V in Pow.
  exists (2*v-q). rewrite Z.mul_sub_distr_r, <-Z.mul_assoc, (Z.mul_comm q). lia.
Qed.
End lin3e267_law.

Module lin3e40_w4.
Import lin3e27_geo lin3e39_inst.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Lemma lamT_ge : forall i, 2 <= lamT i.
Proof. induction i as [|i IH]; [unfold lamT, lam2; lia|]. change (lamT (S i)) with (lamNext (lamT i)). apply lamNext_ge. exact IH. Qed.
End lin3e40_w4.

Module lin3e41_fin.
Import lin3e20_zone lin3e27_geo lin3e35_kap lin3e39_inst lin3e38_lvl.
Local Open Scope Z_scope.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma PL_S ka i : PL ka (S i) = Pnx (PL ka i). Proof. reflexivity. Qed.
Lemma Hj9 ka : (2 * S (ka + 9) <= PbK ka)%nat.
Proof. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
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

Module lin3e269_low.
Export e508_to_e510_size.lin3e508_dist.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
End lin3e269_low.

Module lin3e269_middle.
Import lin3e35_hcr lin3e267_law lin3e269_low.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition powZ (b:Z) (n:nat) := b^Z.of_nat n.
Lemma powZ_S b i : powZ b (S i)=b*powZ b i.
Proof. unfold powZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma powZ_plus b i j : powZ b (i+j)=powZ b i*powZ b j.
Proof. unfold powZ. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Theorem target_value ka i : (3<=ka)%nat ->
 9*target ka i+40=powZ 10 i*(1920*powZ 4 ka+388).
Proof.
 intro K. induction i as [|i E].
 - change (powZ 10 0) with 1. unfold powZ. rewrite lK_Z by lia. cbn [target]. ring.
 - rewrite powZ_S. cbn [target]. lia.
Qed.
End lin3e269_middle.

Module lin3e270_range.
Import lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e41_fin lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation span := lin3e41_tow.span.
Local Opaque PL.
(* The row's size and its window both exceed the target by far. *)
Theorem target_bounds ka i : (3<=ka)%nat ->
 (3*span ka i+4<=PL ka (S i))%nat /\ 0<4*target ka i+20<powZ 4 (span ka i).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (lin3e38_win.P2_u ka K : 3*Z.of_nat (PL ka 1)=184*4^Z.of_nat ka-40) as V. pose proof (lin3e38_win.P2_ka ka K) as U. cbv zeta in U.
   pose proof (lK_Z ka ltac:(lia)) as E.
   change (PL ka 1) with (Pnx (lin3e35_kap.PK ka)).
   unfold span. replace (2*0+(ka+5))%nat with (ka+5)%nat by lia.
   rewrite powZ_plus. change (powZ 4 5) with 1024. unfold powZ. cbn [target]. pose proof (Z.pow_le_mono_r 4 3 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
 - rewrite (PL_S ka (S i)). unfold Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia).
   rewrite !powZ_S. cbn [target]. lia.
Qed.
End lin3e270_range.

Module lin3e269_high.
Import lin3e267_law lin3e269_low lin3e269_middle lin3e93_sweep lin3e9_inv lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e108_end.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma powZ_pos b i : 0<b -> 0<powZ b i.
Proof. intro H. apply Z.pow_pos_nonneg;lia. Qed.
Lemma powZ_p4 n : powZ 4 n=p4 n. Proof. rewrite p4_eq. reflexivity. Qed.
(* A price of row i leaves the rest T = target ka i - 4 (or more, by a multiple w of 16), and T >= 3 P + 1 always.  Only row 1 has T = 12 mod 16, where the landing needs
   8 P + 1; there T is about 8.7 P.  Row 0 has about 3.5 P, and every row from the second on at least 21 P. *)
Lemma target_room ka i : (3<=ka)%nat -> 3*Z.of_nat (PL ka (S i))+5<=target ka i /\ (i=1%nat -> 8*Z.of_nat (PL ka (S i))+5<=target ka i).
Proof.
 intro K. pose proof (lin3e38_win.P2_u ka K : 3*Z.of_nat (PL ka 1)=184*4^Z.of_nat ka-40) as U. pose proof (lK_Z ka ltac:(lia)) as L.
 induction i as [|i [I _]];[cbn [target];lia|]. change (PL ka (S (S i))) with (Pnx (PL ka (S i))). unfold Pnx. cbn [target].
 split;[lia|]. intros [= ->]. cbn [target] in *. lia.
Qed.
Lemma target_16 ka i : target ka i mod 16=match i with O=>12 | 1%nat=>0 | _=>8 end.
Proof.
 induction i as [|i I];[cbn [target];lia|]. cbn [target]. destruct i as [|[|i]];lia.
Qed.
Lemma target_amount ka i h w : (3<=ka)%nat -> (16|w) -> 0<=w -> target ka i+w<=mZ h -> lowAmount (PL ka (S i)) h (target ka i+w-4).
Proof.
 intros K [q ->] W0 B. destruct (target_room ka i K) as [L E]. pose proof (target_16 ka i) as M.
 split;[destruct i as [|[|i]];lia|]. split;[lia|]. intro N. destruct i as [|[|i]];[lia|specialize (E eq_refl);lia|lia].
Qed.
End lin3e269_high.

Module lin3e267_class.
Import lin3e38_lvl lin3e39_inst lin3e40_reg lin3e40_w4 lin3e108_end.
Local Open Scope nat_scope.
Definition windows ka i h c := window (PL ka (S i)) h c.
Local Opaque PL kapT lamT.
(* Marker tests can use a larger window than the row's own residue. *)
Theorem valid_window ka i h c :
 3<=ka -> windows ka i h c ->
 let P:=PL ka (S i) in let D:=(12*Z.of_nat P+16)%Z in
 lin3e40_lvg.LvG P h c (lamT i) (9*Z.of_nat P+111) ((4^Z.of_nat P-D)/4)%Z.
Proof. intros K X P D. exact (LvG_R _ h c (lamT i) (lin3e104_cst.szPL ka (S i) K) (lamT_ge _) X). Qed.
End lin3e267_class.

Module lin3e316_wide.
Import lin3e41_tow lin3e9_unit lin3e40_lvg lin3e38_sz lin3e108_end.
Local Open Scope Z_scope.
Definition wide d := RegSz (dP d) /\ window (dP d) (dh d) (dc d).
Theorem wide_lands d :
 wide d -> LandOb (dP d) (dh d) (dc d) (dlo d) (AP (dP d)).
Proof.
 intros (R & W). exact (LandOb_W _ _ _ (dlo d) R W ltac:(unfold dlo;lia)).
Qed.
End lin3e316_wide.

Module lin3e722_gap.
Import lin3e9_unit lin3e20_zone lin3e27_merge lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma og_digit P : RegA P -> (P mod 4=0)%nat ->
 OGc (S P) (KR P) mod 4=2.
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
