(* 27 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e126_to_e133_vlife
 e12_to_e12_place e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_aend_to_aend e35_to_e702_origin
 e37_to_e127_toti e50_to_e87_run e51_to_z07_low e54_to_e90_res e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e93_to_e191_boundary e9_to_e16_pi r_to_t_count
 s_frame_to_shed.
From L3 Require lin3e106_width.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e137_cnt.
Import List lin3e78_old Znumtheory Zpow_facts lin3d27_death lin3e69_seq lin3e35_kap lin3e63_step lin3e72_ind lin3e69_stop lin3e72_join.
Local Open Scope Z_scope.
Definition kL (m : nat) : nat := lin3e63_step.kOf (seqL m).
Lemma pow4_lin (n : nat) : 3 * Z.of_nat n + 1 <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_closed m :
  3 * (2 * Z.of_nat (kL m) + Z.of_nat m + (if Nat.even m then 4 else 5) - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) (seqL m) Hm HN HL) as [Ko Ke].
  pose proof (lev_pa (S m) (seqL m) Hm HN HL) as Pa. pose proof (lev_a4 (S m) (seqL m) Hm HN HL) as A4.
  replace (m + 2)%nat with (S (S m)) by lia. unfold kL.
  destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E). specialize (Ko Ho). lia.
  - assert (He : Nat.even (S m) = true).
    { rewrite Nat.even_succ. unfold Nat.odd. rewrite E. reflexivity. }
    specialize (Ke He). lia.
Qed.
Lemma atom4 m : exists q, 4 ^ Z.of_nat (m + 2) - 1 = 3 * (4 * q + 1) /\ Z.of_nat m + 1 <= q.
Proof.
  assert (D : exists t, 4 ^ Z.of_nat (m + 1) - 1 = 3 * t).
  { induction m as [|m IH]; [exists 1; reflexivity|]. destruct IH as [t Et].
    exists (4 * t + 1). replace (S m + 1)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  destruct D as [t Et]. exists t.
  pose proof (pow4_lin (m + 1)) as B.
  replace (m + 2)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_form m : exists q r : Z, Z.of_nat m + 1 <= q /\ Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) /\ 0 <= r /\
  Z.of_nat (kL m) = 23 * (4 * q + 1) - r + (if Nat.even m then 4 else 3).
Proof.
  destruct (atom4 m) as (q & Eq & Hq). pose proof (kL_closed m) as K. rewrite Eq in K.
  exists q, (Z.of_nat (m / 2)).
  pose proof (Nat.div_mod_eq m 2) as DM.
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. assert (m mod 2 = 0)%nat by (rewrite Eh, Nat.mul_comm; apply Nat.Div0.mod_mul). lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh].
    assert (m mod 2 = 1)%nat by (rewrite Eh, Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add; reflexivity). lia.
Qed.
Lemma kL_ge m : (23 * m + 100 <= kL m)%nat.
Proof. destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). destruct (Nat.even m); lia. Qed.
Lemma Zeven_nat (n : nat) : Nat.even n = Z.even (Z.of_nat n).
Proof.
  destruct (Nat.even n) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h ->]. rewrite Nat2Z.inj_mul. symmetry. apply Z.even_spec. exists (Z.of_nat h). lia.
  - assert (O : Nat.odd n = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h ->]. symmetry.
    replace (Z.of_nat (2 * h + 1)) with (1 + 2 * Z.of_nat h) by lia.
    rewrite Z.even_add_mul_2. reflexivity.
Qed.
Definition hf (m : nat) : nat := ((m + 1) / 2)%nat.
Lemma hf_form m r : Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) -> Z.of_nat (hf m) = r + (if Nat.even m then 0 else 1).
Proof.
  intro E. unfold hf. pose proof (Nat.div_mod_eq (m + 1) 2) as DM. pose proof (Nat.mod_upper_bound (m + 1) 2 ltac:(lia)) as MB.
  destruct (Nat.even m); lia.
Qed.
Theorem kL_par m : Nat.even (kL m) = Nat.odd (hf m).
Proof.
  destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). pose proof (hf_form m r Em) as Eh.
  unfold Nat.odd. rewrite !Zeven_nat, Ek, Eh.
  destruct (Nat.even m).
  - replace (23 * (4 * q + 1) - r + 4) with ((27 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (27 - r) with ((r + 0) + 1 + 2 * (13 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 0)); reflexivity.
  - replace (23 * (4 * q + 1) - r + 3) with ((26 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (26 - r) with ((r + 1) + 1 + 2 * (12 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 1)); reflexivity.
Qed.
Definition cntA (m : nat) (irr : bool) : nat :=
  if Nat.even m then (if irr then kL m - 1 else kL m)%nat else (if irr then kL m else S (kL m)).
Definition cntF (m : nat) : nat := if Nat.even m then (kL m - 1)%nat else S (kL m).
Lemma kL_ev m : Nat.even m = true -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 4 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_od m : Nat.even m = false -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 5 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_num m (P c v : Z) : 4 ^ Z.of_nat (m + 2) = P -> (if Nat.even m then 4 else 5) = c ->
  3 * (2 * v + Z.of_nat m + c - 12) = 46 * (P - 1) -> Z.of_nat (kL m) = v.
Proof.
  intros EP Ec Ev. pose proof (kL_closed m) as K. rewrite EP, Ec in K. revert K. generalize (Z.of_nat (kL m)). intros x K. lia.
Qed.
Lemma kL_vals : Z.of_nat (kL 0) = 119 /\ Z.of_nat (kL 1) = 486 /\ Z.of_nat (kL 2) = 1958 /\ Z.of_nat (kL 3) = 7845 /\
  Z.of_nat (kL 4) = 31397 /\ Z.of_nat (kL 5) = 125604 /\ Z.of_nat (kL 6) = 502436 /\ Z.of_nat (kL 7) = 2009763.
Proof.
  split; [exact (kL_num 0 16 4 119 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 1 64 5 486 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 2 256 4 1958 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 3 1024 5 7845 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 4 4096 4 31397 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 5 16384 5 125604 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 6 65536 4 502436 eq_refl eq_refl eq_refl)|exact (kL_num 7 262144 5 2009763 eq_refl eq_refl eq_refl)].
Qed.
Lemma cntF_Z m : Z.of_nat (cntF m) = Z.of_nat (kL m) + (if Nat.even m then -1 else 1).
Proof. pose proof (kL_ge m) as G. unfold cntF. destruct (Nat.even m); lia. Qed.
Lemma cntF_vals : Z.of_nat (cntF 1) = 487 /\ Z.of_nat (cntF 2) = 1957 /\ Z.of_nat (cntF 3) = 7846 /\ Z.of_nat (cntF 4) = 31396 /\
  Z.of_nat (cntF 5) = 125605 /\ Z.of_nat (cntF 6) = 502435 /\ Z.of_nat (cntF 7) = 2009764.
Proof.
  destruct kL_vals as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  rewrite !cntF_Z, H1, H2, H3, H4, H5, H6, H7. repeat split; reflexivity.
Qed.
End lin3e137_cnt.

Module lin3e196_spill.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d26_debris lin3d27_death lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap
 lin3e36_res lin3e78_old lin3e137_cnt lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e22_aend lin3e26_step lin3e35_cst lin3e82_word
 lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3s7_blk.
Local Open Scope nat_scope.
Definition costE q (x:Z) :=
  (x + 2*Z.of_nat q + Z.of_N (lin3r20_round.gB q 0) + Z.of_nat (cOv q))%Z.
Definition sent q (x:Z) W n :=
  (x + 2*Z.of_nat q + Z.of_N (cellsW W) + Z.of_nat n)%Z.
Lemma spend q a : a < Lp q ->
 Z.of_nat (usedF (FE q tE) a a + cOv q) = costE q (Ew (blk q a)).
Proof.
  intro H. pose proof (psiE_life q (N.of_nat a) ltac:(rewrite LpN_eq; lia)) as L.
  rewrite usedFN_eq, blkN_eq, Ew_Ev in L. unfold costE. lia.
Qed.
Theorem spill q W G l K n r :
  length W = q -> 1 <= q ->
  (12*Z.of_nat q <= Ew W)%Z ->
  (2 * Ew W + 16 * Z.of_nat q + 4 <= Z.of_nat G)%Z ->
  exists u g, Z.of_nat u = sent q (Ew W) W n /\
    Z.of_nat g = (Z.of_nat G - costE q (Ew W))%Z /\
    cfgR (ls l K) n (chX W) ([S0]^^G *> r) -[tm]->+
    CHr l K (repeat Tp (S (3+u))) (WOv q *> [S0]^^g *> r).
Proof.
  intros L Q E B.
  assert (H : Rep (KE, [],q,(Ew W-Z.of_nat G)%Z) W (N.of_nat G)).
  { split; [intro P; rewrite P in L; cbn in L; lia|].
    split; [exact L|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  destruct (canon_gap _ _ _ _ _ _ H ltac:(cbn [hv]; lia) ltac:(lia))
     as (w & c & O & I & M & V & C & R).
  cbn [hv] in V. rewrite !Nat2N.id in R.
  destruct (can_blk w q O M I) as (a & A & _ & D & T).
  pose proof (lin3e35_cst.cellsW_le w) as U. rewrite M in U.
  pose proof (usedF_le4 (FE q tE) a (or_introl eq_refl) ltac:(cbn [maxS]; lia) a (le_n _)) as J.
  pose proof (proj1 (cOv_spec q)) as F.
  set (g := G - (c + (usedF (FE q tE) a a + cOv q))).
  destruct (R (ls l K) n r) as (t & Y & X).
  rewrite !cl_P in X by (try discriminate; reflexivity).
  rewrite L, M in X. exists (3*a+t), g.
  split; [unfold sent; lia|]. split.
  - pose proof (spend q a D) as P. rewrite <- A in P. unfold g, costE in *. lia.
  - eapply evstep_progress_trans; [exact Y|].
    rewrite A. replace (G-c) with (usedF (FE q tE) a a + cOv q + g) by (unfold g; lia).
    exact (bc_ovf_x q a l K t g r D).
Qed.
Definition token ka i := fst (lin3e78_old.chk ka i).
Definition bridgeGap ka i :=
  (sent (PbK ka) (strength ka i) (fresh ka i) (3 + token ka i) - 1)%Z.
Definition farGap ka i :=
  (6 * Z.of_nat (Lp (P0K ka)) - 4 - costE (PbK ka) (strength ka i))%Z.
Theorem first_overflow ka i l K r :
  3 <= ka -> i <= i0K ka ->
  exists u g, Z.of_nat u = (bridgeGap ka i + 1)%Z /\ Z.of_nat g = farGap ka i /\
  atFirst ka i (ls l K) r -[tm]->+
    CHr l K (repeat Tp (S (3+u)))
      (WOv (PbK ka) *> [S0]^^g *> trainD (P0K ka - 1) r).
Proof.
  intros H I. destruct (fresh_E ka i H ltac:(lia)) as [L E].
  destruct (fresh_bounds ka i H ltac:(lia)) as [A B].
  destruct (spill (PbK ka) (fresh ka i) (6*Lp (P0K ka)-4) l K
    (3+token ka i) (trainD (P0K ka - 1) r) L ltac:(unfold PbK; lia)
    ltac:(lia) ltac:(lia)) as (u & g & U & G & R).
  exists u,g. split; [unfold bridgeGap; rewrite E in U; lia|].
  split; [unfold farGap; rewrite E in G; lia|exact R].
Qed.
Definition second ka i l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
  ([S0]^^(Z.to_nat (bridgeGap ka i)) *> WOv (PbK ka) *>
   [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r).
Theorem two_chunks ka i l r : 3 <= ka -> i <= i0K ka ->
 CHr (resN l [lin3e78_old.chk ka i; lin3e78_old.chk ka (S i)])
   (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ second ka i l r /\
 (0 <= bridgeGap ka i /\ 0 <= farGap ka i)%Z.
Proof.
  intros H I.
  destruct (first_overflow ka i (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i)))) r H I)
     as (u & g & U & G & R).
  assert (P : 1 <= u).
  { unfold bridgeGap, sent in U. pose proof (fresh_bounds ka i H ltac:(lia)). lia. }
  split; [|lia].
  eapply progress_trans; [apply (open_chunk ka i)|].
  eapply progress_trans; [exact R|].
  eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+u))) _
      (Forall_nil _) eq_refl)|].
  change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
  replace (3+u) with (4+Z.to_nat (bridgeGap ka i)) by lia.
  rewrite lin3t_lang.zeros_split. unfold second.
  replace (Z.to_nat (farGap ka i)) with g by lia. apply thaw. apply birth.
Qed.
Definition pairAt m (irr:bool) L gd R :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  second ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R).
End lin3e196_spill.

Module lin3e196_short.
Import List lin3e98_train lin3r_rules lin3t_round lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry
 lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e93_sweep lin3e107_cfold lin3m2_ahalf lin3s7_blk lin3e19_land lin3e19_can
 lin3r20_jumpc lin3e36_ar lin3e21_reg lin3e196_spill.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma value_lower p (y:N) :
  (y mod 4 = 0 -> y < 2 * 4 ^ N.of_nat (S p) ->
  y <= 3*(valW (lowW y p) + offO p (hOf p y)))%N.
Proof.
  intros M H. destruct (dec_val p y M H) as [D V].
  pose proof (T_rel (lowW y p)) as T.
  pose proof (Lp_Z p) as L. rewrite <- p4_Zr in L.
  unfold offO, offR. cbn [isOdd levF].
  unfold hvO in V. destruct D as [D|D]; rewrite D in V |- *;
   rewrite ?LpN_eq; cbn [N.eqb]; lia.
Qed.
Lemma token_bound ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  2*Z.of_nat (token ka i) <= strength ka i + 18.
Proof.
  intros H I. pose proof (value_lower _ _ (divisible ka i H I) (o_lt ka i H I)) as T.
  pose proof (Lp_Z (P0K ka)) as L. rewrite (WWZ ka H) in L.
  pose proof (o_YZ ka i H I) as Y. pose proof (fresh_bounds ka i H I) as B.
  unfold token, lin3e78_old.chk; cbn [fst]. unfold nk, wk, Yk, s0N.
  rewrite (gk_GK ka H 0 i), LpN_eq. cbn [Nat.add].
  unfold strength in *. lia.
Qed.
Lemma growth ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  16 * strength ka i <= strength ka (S i).
Proof.
  intros H J.
  pose proof (lZ ka H). pose proof (WuZ ka H).
  unfold strength. rewrite (o_sZ ka i H), (o_sZ ka (S i) H), Nat2N.inj_succ, N.pow_succ_r'.
  change (Ai (S i)) with (16*Ai i+3)%N.
  rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold cz. lia.
Qed.
Theorem gap_range ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  12 * Z.of_nat (PbK ka) + 4 <= bridgeGap ka i /\
  4 * bridgeGap ka i + 12 * Z.of_nat (PbK ka) < strength ka (S i).
Proof.
  intros H J. assert (I : (i <= S (i0K ka))%nat) by lia.
  pose proof (token_bound ka i H I) as T.
  pose proof (growth ka i H J) as G.
  pose proof (fresh_bounds ka i H I) as F.
  pose proof (lin3e35_cst.cellsW_le (fresh ka i)) as L.
  rewrite (proj1 (fresh_E ka i H I)) in L.
  pose proof (Pb_val ka H). unfold bridgeGap,sent. lia.
Qed.
Import lin3e15_psi lin3e190_merge.
Local Open Scope nat_scope.
Definition stopped q (V:Z) B X n h :=
  okG X /\ length X = q /\ ~ In pBp X /\
  (Ew X - Z.of_nat h = V)%Z /\ full KE [] X n h = B /\ h < 4.
Theorem stop_at q V B W n g :
  data KE [] q V B W n g -> (0 <= V)%Z ->
  exists X m h, stopped q V B X m h /\
  forall l r, packet KE [] W l n g r -[tm]->* packet KE [] X l m h r.
Proof.
  intros (Nw & H & L & D & E & F) A.
  destruct (settle KE [] W n g H Nw D) as (Y & t & b & O & _ & M & T & U & R).
  destruct (jumpS [] (Forall_nil _) tE (or_introl eq_refl) Y (N.of_nat b)
    (ne_len W Y Nw M) ltac:(lia)) as (X & j & P & I & Q & C & _ & J).
  rewrite Nat2N.id in J.
  set (h := N.to_nat (N.of_nat b mod 4)) in *.
  assert (Rx : forall l r, packet KE [] Y l t b r -[tm]->* packet KE [] X l (3*j+t) h r).
  { intros l r. exact (J l t r). }
  exists X,(3*j+t),h. split.
  - pose proof (conserve_K KE [] Y t ([S0]^^b) KE [] X (3*j+t) ([S0]^^h) Rx) as CX.
    rewrite !lin3e107_cons.len_p1 in CX.
    unfold stopped, full in *. split; [exact (C O)|]. unfold h in *. repeat split; auto; clear - L M P E T I F U CX;lia.
  - intros. eapply evstep_trans; [apply R|apply Rx].
Qed.
Definition atV ka i := (strength ka (S i) - bridgeGap ka i)%Z.
Definition atB ka i := full KE [] (fresh ka (S i)) (3+token ka (S i)) (Z.to_nat (bridgeGap ka i)).
Definition rest ka i r :=
  WOv (PbK ka) *> [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r.
Definition contact ka i X n h l r :=
  packet KE [] X l n h (rest ka i r).
Theorem reaches_contact ka i : 3 <= ka -> i <= i0K ka ->
  exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  (12*Z.of_nat (PbK ka) < atV ka i)%Z /\
  forall l r, second ka i l r -[tm]->* contact ka i X n h l r.
Proof.
  intros H I. destruct (fresh_E ka (S i) H ltac:(lia)) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|]. split; [unfold atV; lia|].
  intros. exact (R l (rest ka i r)).
Qed.
End lin3e196_short.

Module lin3e196_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d31_child lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt
 lin3e196_entry lin3e196_balance lin3b1_jump lin3r20_round lin3e35_cst lin3m2_ahalf lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue
 lin3c3_marker lin3t_lang lin3e16_child.
Local Open Scope nat_scope.
Lemma freeze_ok X : ~ In pBp X -> forall a K,
  exists b L, lin3s_frame.psweep (a::K) (enc (dg X ++ [0])) = Some (2::b::L).
Proof.
  induction X as [|x X IH]; intros H a K.
  - exists a,K. reflexivity.
  - assert (M : ~ In pBp X) by (intro J; apply H; right; exact J).
    destruct x; try (exfalso; apply H; left; reflexivity);
      cbn [dg pdig app enc dgt repeat lin3s_frame.psweep]; apply IH; exact M.
Qed.
Definition birth_cost p c :=
  dsweep (Vpl (S p)) tE = Some (enc (phiO p (2*Lp p-2)), tE,c).
Lemma born p : 1 <= p -> exists c, birth_cost p c /\ c <= 4.
Proof.
  intro P. destruct (child7_plain p tE P (or_introl eq_refl)) as [c D].
  exists c. split; [exact D|].
  unfold Vpl, WP in D. rewrite (WP_split p P) in D. cbn [dg pdig app] in D.
  change (1 :: 0 :: dg (blk p (Lp p - 2)) ++ [0]) with ([1;0] ++ dg (blk p (Lp p - 2)) ++ [0]) in D.
  rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in D.
  destruct (rnd (blk p (Lp p - 2))) as [[v d] e]. destruct e; inversion D; lia.
Qed.
Lemma far_room ka i : 3 <= ka -> i <= i0K ka ->
 (3 * Z.of_nat (Lp (P0K ka)) + 4 <= farGap ka i)%Z.
Proof.
  intros H I. destruct (fresh_bounds ka i H ltac:(lia)) as [A B].
  pose proof (proj1 (cOv_spec (PbK ka))) as F.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as J. rewrite blk_len in J.
  unfold farGap, costE, lin3r20_round.gB.
  change 0%N with (N.of_nat 0) at 1. rewrite blkN_eq. pose proof (Pb_val ka H). lia.
Qed.
Definition newborn ka i l r n h b L c :=
  cfgR (ls l (c7toks (keyE h) b ++ L ++ [0; 3+n])) 2
    (enc (phiO (P0K ka) (2*Lp (P0K ka)-2)))
    ([S0]^^(Z.to_nat (farGap ka i) - c) *> trainD (P0K ka - 1) r).
Theorem spawn ka i X n h :
  3 <= ka -> i <= i0K ka ->
  stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
  exists b L c, birth_cost (P0K ka) c /\ c <= 4 /\
    lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
    Forall (le 2) (c7toks (keyE h) b ++ L) /\
    forall l r, contact ka i X n h l r -[tm]->+ newborn ka i l r n h b L c.
Proof.
  intros H I (_ & _ & N & _ & _ & B).
  assert (P : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (born _ P) as (c & D & F).
  destruct (freeze_ok X N 3 []) as (b & L & M).
  exists b,L,c. split; [exact D|]. split; [exact F|]. split; [exact M|]. split.
  - pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) M)) as T.
    inversion T; subst. inversion H3; subst.
    destruct h as [|[|[|h]]]; cbn [keyE c7toks]; repeat (apply Forall_cons; [lia|]); assumption.
  - intros l r. pose proof (far_room ka i H ltac:(lia)) as A.
    unfold birth_cost in D. rewrite (Vpl_head _ P) in D.
    pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
       ([S0]^^(Z.to_nat (farGap ka i)-c) *> trainD (P0K ka - 1) r) M D) as Y.
    rewrite frozen_ls', keyE_T, keyE_g in Y by lia.
    unfold contact, rest. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
    replace (Z.to_nat (farGap ka i)) with (c + (Z.to_nat (farGap ka i)-c)) by lia.
    rewrite zeros_split. exact Y.
Qed.
Definition opening_data ka i X n h b L c :=
  stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  birth_cost (P0K ka) c /\ c <= 4 /\
  lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
  Forall (le 2) (c7toks (keyE h) b ++ L).
Definition opened m (irr:bool) L gd R n h b K c :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  newborn ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R) n h b K c.
End lin3e196_born.

Module lin3e197_bounds.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e136_gap lin3m2_ahalf
 lin3e36_ar lin3e196_spill lin3e93_sweep lin3e197_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma space2 ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  65536 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma safe_range l W E A p s :
  21 <= l -> 1 <= E -> 5*A+1=E -> p=23*l+4 ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  64*p+100 <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  64*(4*cz l*W*E - 4*W + 2*s - 8) + 1024*p+1024 <= W*W.
Proof.
  intros Hl He Ha Hp HW Hs. unfold cz in *.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  split; nia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. rewrite p4_eq, (WWZ ka H). unfold strength.
  apply safe_range with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|exact (PZ ka H)|exact (space2 ka i H I)|exact (o_sZ ka i H)].
Qed.
Lemma first_scale p : (1<=p)%nat -> 2*Z.of_nat (gap1 p) = p4 (S p)-4.
Proof.
  destruct p; [lia|]. intros _. unfold gap1. replace (S p-1)%nat with p by lia.
  rewrite base_scale, p4_Lp. lia.
Qed.
Definition left_gap ka i c := (Z.to_nat (farGap ka i) - c)%nat.
Theorem enabled ka i c : (3<=ka)%nat -> (i<=S (i0K ka))%nat -> (c<=4)%nat ->
  permit (P0K ka) (left_gap ka i c).
Proof.
  intros H I C.
  pose proof (first_room ka i H I) as B.
  pose proof (PZ ka H). pose proof (lZ ka H).
  assert (P : (2<=P0K ka)%nat) by lia.
  pose proof (first_scale _ ltac:(exact (Nat.le_trans _ _ _ (le_S _ _ (le_n 1)) P))) as J.
  pose proof (p4_Lp (P0K ka)) as A.
  pose proof (cw0_le (P0K ka) ltac:(lia)) as T.
  pose proof (proj1 (cOv_spec (PbK ka))) as U.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as D. rewrite blk_len in D.
  unfold permit, surplus, left_gap, farGap, costE, lin3r20_round.gB, bk,offh.
  change 0%N with (N.of_nat 0). rewrite blkN_eq. cbn [Nat.eqb].
  replace (S (P0K ka)-1)%nat with (P0K ka) by lia.
  unfold PbK in *. repeat split; lia.
Qed.
Lemma shrink_info p G : permit p G ->
  (N.of_nat (shrink p G) mod 4 = 2)%N /\
  Ew (W0 p) - Z.of_nat (shrink p G) =
     p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4 /\
  4 ^ Z.of_nat (p-1) + 12*Z.of_nat (p+(p-1)+2) <= Ew (W0 p) - Z.of_nat (shrink p G).
Proof.
  intros (P & _ & L & U). pose proof (first_scale p ltac:(lia)) as D.
  pose proof (small_bk p ltac:(lia)) as S0.
  pose proof (p4S p) as T. rewrite <- !p4_eq in T.
  pose proof (p4S (p-1)) as M. replace (S (p-1)) with p in M by lia. rewrite <- p4_eq in M.
  destruct (Ew4 (W0 p)) as [x H].
  assert (E : Z.of_nat (shrink p G) =
    Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
  { unfold shrink. rewrite Z2Nat.id; lia. }
  split; [|split; lia].
  apply N2Z.inj. rewrite N2Z.inj_mod, nat_N_Z.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4.
  symmetry. apply (Z.mod_unique _ _ (2*4^Z.of_nat (p-1) - 2 - surplus p G - 4*4^Z.of_nat (p-1) + x)).
  - left. lia.
  - lia.
Qed.
End lin3e197_bounds.

Module lin3e197_dash.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d31_child lin3d31_death lin3e196_entry lin3e17_any lin3e82_word lin3e107_cfold
 lin3e136_gap lin3e17_val lin3e98_train lin3e107_cons lin3c3_marker lin3e51_wake lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e48_abse.
Local Open Scope nat_scope.
Definition afterI p G := (p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4)%Z.
Definition afterE p G := (16*absI (afterI p G) (dtsN (p-1))+16)%Z.
Definition wide p := 2*p+1.
Lemma finish_d p G : permit p G ->
 exists X k, length X = wide p /\ Ew X = afterE p G /\
 forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r).
Proof.
 intro H. destruct (shrink_info _ _ H) as (M & E & U).
 destruct (W0_facts p ltac:(destruct H;lia)) as (_ & L & N & R & _).
 set (g := N.of_nat (shrink p G)) in *.
 destruct (AnyE_dts2 (p-1) (Ew (W0 p)-Z.of_N g)%Z g 0%Z ltac:(rewrite M; clear; lia) ltac:(lia)
     ltac:(unfold g; lia)) as (HA & HB & HC).
 destruct (abs_anyC [0] ltac:(repeat constructor) (dtsN (p-1)) _ _ N HA)
     as (Y & j & LY & EY & _ & T). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro J; rewrite J in LY; cbn in LY; destruct H; (clear - H HC L LY M g;lia)) HC ltac:(clear - EY HB HC M g;lia))
     as (X & k & LX & EX & Q).
 exists X,(k+j). split; [unfold wide; destruct H; (clear - H HC L LX LY M g;lia)|].
 split; [unfold afterE,afterI; rewrite EX,EY; unfold g; rewrite nat_N_Z,E; reflexivity|].
 intros l r. unfold launch. rewrite R, <- dts_dtsN. unfold g in T. rewrite Nat2N.id in T.
 eapply evstep_trans; [exact (T l 2 (DdE *> r))|].
 replace (3*(k+j)+2) with (3*k+(3*j+2)) by (clear;lia). apply Q.
Qed.
Lemma all_train p : dgaps p ++ [6] = dts (S p).
Proof. induction p; [reflexivity|]. cbn [dgaps app]. rewrite IHp. reflexivity. Qed.
Lemma first_train p r : 2 <= p -> trainD (p-1) r =
  mk6 *> [S0]^^(gap1 p) *> trainR (dts (p-1)) r.
Proof.
  intro P. unfold trainD. rewrite all_train. reflexivity.
Qed.
Definition span p G :=
  cl KE [0] (W0 p) + shrink p G + length (trainL (dts (p-1))) + 16.
Lemma finish_span p G X k :
  (forall l r, launch p l (shrink p G) (trainR (dts (p-1)) (DdE *> r)) -[tm]->*
     cfgR l (3*k+2) (regP [0] X) (tc t1 *> r)) ->
  1<=p -> 3*k+2 + cl K1 [0] X = span p G.
Proof.
  intros H P. destruct (W0_facts p P) as (_ & _ & _ & E & _).
  assert (R : forall l r, cfgK KE [0] (W0 p) l 2
    (([S0]^^(shrink p G) ++ trainL (dts (p-1)) ++ DdE) *> r) -[tm]->*
     cfgK K1 [0] X l (3*k+2) ([] *> r)).
  { intros l r. specialize (H l r). unfold launch in H.
    rewrite trainR_L, E in H. rewrite !Str_app_assoc. exact H. }
  pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ R) as C.
  rewrite !length_app, len_p1 in C. change (length DdE) with 14 in C.
  cbn [length] in C. unfold span. lia.
Qed.
Definition out_spec p G X n := length X = wide p /\ Ew X = afterE p G /\
  n + cl K1 [0] X = span p G.
Definition drop_spec p G x :=
  x + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Theorem child_path p G : permit p G ->
 exists X n, out_spec p G X n /\
 forall l r, exists x, drop_spec p G x /\
  launch p l G (trainD (p-1) (DdE *> r)) -[tm]->+
  cfgR (ls l [2;x]) n (regP [0] X) (tc t1 *> r).
Proof.
  intro H. pose proof (proj1 H) as P.
  destruct (finish_d p G H) as (X & k & L & E & Q).
  exists X, (3*k+2). split; [exact (conj L (conj E (finish_span _ _ _ _ Q ltac:(lia))))|].
  intros l r. rewrite first_train by exact P.
  destruct (one_descent p G H l (trainR (dts (p-1)) (DdE *> r))) as (x & T & D).
  exists x. split; [exact D|]. eapply progress_evstep_trans; [exact T|apply Q].
Qed.
End lin3e197_dash.

Module lin3e197_span.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e137_cnt lin3e82_word lin3e136_gap lin3e196_born lin3e98_train lin3c3_marker lin3e197_turn lin3e197_bounds lin3e197_dash lin3e136_d1 lin3e12_place
 lin3c9_glue lin3e93_sweep.
Local Open Scope nat_scope.
Definition leave m (irr:bool) L gd R n h b K x Z j :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  let l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))) in
  let parent := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]) in
  cfgR (ls parent [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> R).
Definition opening_result ka i X n h b K c x Z j :=
  let p := P0K ka in let G := left_gap ka i c in
  opening_data ka i X n h b K c /\ drop_spec p G x /\ out_spec p G Z j.
Lemma wide_floor p G : permit p G ->
  (12*Z.of_nat (wide p) <= afterE p G)%Z.
Proof.
  intro H. destruct (shrink_info _ _ H) as (M & E & U).
  destruct (AnyE_dts2 (p-1) (afterI p G) (N.of_nat (shrink p G))
    (12 * Z.of_nat (p+(p-1)+2))%Z ltac:(rewrite M; clear; lia) ltac:(lia) ltac:(unfold afterI;lia)) as (_ & T & _).
  unfold afterE,wide. destruct H. lia.
Qed.
Definition toll p G :=
 (afterE p G + p4 (S (wide p)) + 8*Z.of_nat (Lp (wide p-1)) + 8)%Z.
Definition top_exit p G :=
 (Z.of_nat (span p G) + afterE p G + p4 (S (wide p)) - 4*Z.of_nat (wide p) - 4)%Z.
Definition behind q g r :=
  [S0]^^(6*Lp (q-1)) *> trainR (dtr (q-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Theorem large_death p G Z j gd : permit p G -> out_spec p G Z j ->
  (toll p G <= Z.of_nat gd)%Z ->
  forall l r, exists y,
  cfgR l j (regP [0] Z) (tc t1 *> [S0]^^gd *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r) /\
    Z.of_nat y = top_exit p G /\ 2<=y.
Proof.
 intros H (L & E & B) U l r.
 pose proof (wide_floor _ _ H) as Y. pose proof (proj1 H) as P.
 assert (Q : 2<=wide p) by (unfold wide;lia).
 assert (F : (0<=p4 (S (wide p)))%Z) by (rewrite p4_Lp;lia).
 set (V := (afterE p G-Z.of_nat gd)%Z).
 assert (T : Rep (K1,[0],wide p,V) Z (N.of_nat gd)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,V. cbn [hv]. lia. }
 unfold toll in U.
 destruct (death_1 0 (wide p) _ _ _ Q T ltac:(unfold V;lia) ltac:(lia)
   ltac:(unfold gdead,V;lia) l j r) as (y & A & C).
 rewrite Nat2N.id in A.
 replace (gdead (wide p) V) with (Z.of_nat gd - toll p G)%Z in A by (unfold gdead,toll,V;lia).
 exists y. split.
 - replace (6*Lp (wide p-1)+2) with (2+6*Lp (wide p-1)) in A by lia.
   exact A.
 - unfold top_exit, V in *. lia.
Qed.
Lemma large_drop p G x : permit p G -> drop_spec p G x -> 2 <= x.
Proof.
 intros (P & B & L & U) H.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 lia.
Qed.
Definition resume l A np x y r :=
 lin3w_wipe.cfgr l np (List.fold_left (fun w t => lin3r_round.wstep t w)
   ([2;y;2;x] ++ A) [Tp]) r.
Theorem parent_return p G Z j gd x A np l r :
 permit p G -> out_spec p G Z j -> drop_spec p G x -> Forall (le 2) A ->
 (toll p G <= Z.of_nat gd)%Z ->
 exists y, Z.of_nat y = top_exit p G /\
 cfgR (ls (ls l (A ++ [0;np])) [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> r)
   -[tm]->+ resume l A np x y (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r).
Proof.
  intros H J D T U. pose proof (large_drop _ _ _ H D) as B.
  destruct (large_death _ _ _ _ _ H J U (ls (ls l (A ++ [0;np])) [2;x]) r) as (y & R & E & Y).
  exists y. split; [exact E|].
  eapply progress_evstep_trans; [exact R|].
  pose proof (lin3w_wipe.resume_parent l np A [2;y;2;x] [Tp]
    (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r)
    ltac:(repeat constructor;lia) T eq_refl) as W.
  unfold lin3w_wipe.CHr in *. rewrite lin3c9_glue.ls_app in W. exact W.
Qed.
End lin3e197_span.

Module lin3e204_digits.
Import lin3k_phi lin3d31_child lin3e17_any lin3e196_short lin3c9_glue lin3s_frame.
Local Open Scope nat_scope.
Definition bitN (b:bool) := if b then 1 else 0.
Lemma stk_join D F : lin3k_phi.stk (D++F) = lin3k_phi.stk F ++ lin3k_phi.stk D.
Proof. unfold lin3k_phi.stk. rewrite map_app,rev_app_distr. reflexivity. Qed.
Lemma digits X ci : forall a L b K Y co e, ~In pBp X ->
 lin3s_frame.psweep (a::L) (lin3k_phi.enc (dg X ++ [0])) = Some (2::b::K) ->
 rndc ci X = (Y,co,e) ->
 (b + bitN ci)::K = lin3k_phi.stk (dg Y) ++ (a+bitN co)::L.
Proof.
 induction X as [|x X IH]; intros a L b K Y co e H S R.
 - cbn in S,R. inversion S. inversion R. reflexivity.
 - apply Decidable.not_or in H as [P Q].
   destruct (rndc ci X) as [[W u] v] eqn:M.
   destruct x; try congruence; cbn [rndc] in R; rewrite M in R;
    inversion R; subst Y co e;
    cbn [dg pdig app lin3k_phi.enc dt repeat lin3s_frame.psweep] in S;
    specialize (IH _ _ b K W u v Q S eq_refl);
    rewrite IH; cbn [dg]; rewrite stk_join, <- app_assoc;
    destruct u; cbn [cy pre pinc pdig lin3k_phi.stk map rev app bitN];
    rewrite ?Nat.add_0_r,?Nat.add_1_r; reflexivity.
Qed.
Definition lastP h := match h with 0=>pC | 1=>pD | 2=>lin3k_phi.pA | _=>pB end.
Theorem saved q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) ->
 exists W, length W=S q /\ Ew W=(4*V+4)%Z /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros (_ & L & P & D & _ & H) U T.
 destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 pose proof (digits _ _ _ _ _ _ _ _ _ P T R) as J.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o. exists (Y++[lastP h]). split;[rewrite length_app; cbn [length];lia|].
 split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - rewrite dg_app. change (c7toks (keyE h) b ++ K = lin3k_phi.stk ([1]++(dg Y++dg [lastP h]))).
   rewrite stk_join, stk_join, <- app_assoc. cbn [bitN] in J.
   destruct h as [|[|[|[|h]]]];try lia;
    cbn [lastP dg pdig keyE c7toks lin3k_phi.stk map rev app Nat.leb bitN] in J |- *;
    rewrite ?Nat.add_0_r,?Nat.add_1_r in J; rewrite J; reflexivity.
Qed.
End lin3e204_digits.

Module lin3e204_body.
Import lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3e17_any lin3c3_marker lin3d14_kappa lin3e93_sweep lin3d0_closure lin3e197_span
 lin3e204_digits lin3e90_inv lin3e90_run lin3e90_pair lin3e126_dv.
Local Open Scope nat_scope.
Definition postY y r := rs (tl0 (repeat Tp (y-2)++[T1;T0])) r.
Lemma body W x y l n r : 3<=x ->
 resume l (lin3k_phi.stk (1::dg W)) n x y r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r).
Proof.
 intro X. unfold resume. rewrite fold_left_app.
 change (lin3w_wipe.cfgr l n
  (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (x-2)++T1::T0::tl0 (repeat Tp (y-2)++[T1;T0]))) r = cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r)).
 replace (x-2) with (S (x-3)) by lia.
 erewrite fw_walk by (apply walk_stk; [discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs (T1 :: T0 :: tl0 (repeat Tp (y - 2) ++ [T1; T0])) r) with (S0 >> (mk6 *> postY y r)). rewrite zeros_snoc'. reflexivity.
Qed.
Definition cap q := 2*q*(1+2*q)+4*(2+2*q).
Lemma capD Y a :
 potD 1 (dg (Y++[a])) <= cap (length Y).
Proof.
 rewrite dg_app. unfold cap.
 assert (E: dg [a]<>[]) by (destruct a;discriminate).
 assert (T: Nat.even (length (dg [a]))=true) by (destruct a;reflexivity).
 pose proof (potD_dgE Y 1 _ E T) as P.
 destruct a;cbn [dg lastP pdig app potD Nat.even length] in *;lia.
Qed.
Lemma stats q W V : length W=S q -> Ew W=(4*V+4)%Z -> (0<V)%Z ->
 Inv (dg W) /\ potD 1 (dg W)<=cap q /\ length (dg W)=2*q+2 /\
 (2*fs (dg W) = 2*p4 (S q)-4-2*V)%Z.
Proof.
 intros L E P. split;[apply AD_dg;lia|]. split.
 - destruct W using rev_ind; [discriminate|]. rewrite length_app in L. cbn [length] in L.
   replace q with (length W) by lia. apply capD.
 - rewrite dg_len',L. split;[lia|]. unfold fs,fin.
   destruct (stD_dg W 0 0) as [_ F]. rewrite L in F. rewrite p4_eq. lia.
Qed.
End lin3e204_body.

Module lin3e204_marker.
Import lin3r_round lin3k_phi lin3d25_train lin3w_episodes lin3e82_word lin3e136_gap lin3c3_marker lin3e51_wake lin3e50_btrain lin3e93_sweep
 lin3e204_body.
Local Open Scope nat_scope.
Definition headroom q := 16*q+24.
Definition postI I y := (4*I+4-Z.of_nat (y-2))%Z.
Definition restE z I r :=
 [S0]^^(6*Lp (z-1)) *> trainR (dts (z-1)) (Db *> [S0]^^(Z.to_nat (gdead z I)) *> mk6 *> r).
Lemma post_split y r : 3<=y -> postY y r = [S0]^^(y-2) *> mk6 *> r.
Proof.
 intro H. unfold postY. replace (y-2) with (S (y-3)) by lia.
 cbn [tl0 repeat app]. rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Lemma mark q I :
 (16*Z.of_nat q+24 <= I)%Z ->
 vmk (KE,[0],q,I) (N.of_nat (headroom q)) =
 Some (KE,[0],S q,(4*I+4-Z.of_nat (headroom q))%Z).
Proof.
 intro H. unfold vmk. rewrite nat_N_Z. unfold lval,headroom. cbn [hv].
 destruct (bres_spec I) as (d & D & B).
 destruct (bres I) as [|[|[|[|a]]]];try lia;
 repeat match goal with |- context[(?u <=? ?v)%Z] => rewrite (proj2 (Z.leb_le u v) ltac:(lia)) end; reflexivity.
Qed.
End lin3e204_marker.

Module lin3e204_room.
Import lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e136_gap lin3e196_short lin3e197_turn
 lin3e197_bounds lin3e197_dash lin3e93_sweep lin3e204_body.
Local Open Scope nat_scope.
Definition debit q := 4*(cap q+1)+32*q+8.
Lemma exp_room p : 10<=p -> (Z.of_nat (debit (S p))+10 <= p4 (S p))%Z.
Proof.
 intro E. induction p as [|p I] ; [lia|].
 destruct (Nat.eq_dec (S p) 10) as [H|H].
 - rewrite H. vm_compute. discriminate.
 - specialize (I ltac:(lia)). rewrite base_scale.
   unfold debit,cap in *. nia.
Qed.
Lemma drop_range p G x : permit p G -> drop_spec p G x -> G <= x /\ (Z.of_nat x <= Z.of_nat G + Z.of_nat (gap1 p)+4)%Z.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia) (Lp p-2) ltac:(lia)) as F. fold (upcost p) in F. lia.
Qed.
Definition backI q V x := (p4 (S q)-2-2*V-Z.of_nat x)%Z.
Theorem room ka i c x : 3<=ka -> i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z.
Proof.
 intros H I C D q V.
 pose proof (enabled _ i c H ltac:(lia) C) as M.
 destruct (drop_range _ _ _ M D) as [X Y].
 destruct M as (A & B & J & _).
 pose proof (gap_range _ _ H I) as T. pose proof (first_room ka (S i) H ltac:(lia)) as U.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_scale (P0K ka) ltac:(lia)).
 unfold q,V,backI,atV,PbK in *. unfold surplus in J.
 rewrite base_scale. pose proof (p4_Lp (P0K ka)).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)). repeat split;lia.
Qed.
End lin3e204_room.

Module lin3e204_end.
Import lin3r_round lin3w_wipe lin3e35_kap lin3e17_any lin3e196_short lin3e93_sweep lin3e204_room lin3e204_marker.
Local Open Scope nat_scope.
Definition far_enough ka y := (64*p4 (S (PbK ka)) <= Z.of_nat y)%Z.
Lemma far_large ka z y : PbK ka+3<=z -> (p4 (S z)<=Z.of_nat y)%Z -> far_enough ka y.
Proof.
 intros L H. unfold far_enough. rewrite p4_eq in *.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (S (S (PbK ka)))))) (Z.of_nat (S z)) ltac:(lia) ltac:(lia)) as U.
 rewrite p4S,p4S,p4S in U. lia.
Qed.
Definition endI ka i x y := postI (backI (PbK ka) (atV ka i) x) y.
Definition dead ka i x y l u r :=
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S (PbK ka)) (endI ka i x y) r).
End lin3e204_end.

Module lin3e205_turn.
Import List lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3w_episodes lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry
 lin3e196_balance lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3e196_spill lin3c3_marker lin3t_lang lin3e196_born lin3e197_turn.
Local Open Scope nat_scope.
Definition slack ka i u :=
 (Z.of_nat u - 6 - costE (PbK ka) (strength ka i))%Z.
Definition input ka i u l r :=
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) [2;u] [Tp] r.
Definition suffix ka i u r :=
 WOv (PbK ka) *> [S0]^^(Z.to_nat (slack ka i u)) *> mk6 *> r.
Definition facing ka i u l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
 ([S0]^^(Z.to_nat (bridgeGap ka i)) *> suffix ka i u r).
Lemma peel u r : 3<=u ->
 rs (tl0 (lin3w_episodes.fw [2;u] [Tp])) r = [S0]^^(u-2) *> mk6 *> r.
Proof.
 intro H. unfold lin3w_episodes.fw. cbn [fold_left]. unfold lin3r_round.wstep. cbn [tl0 app repeat Nat.sub].
 replace (u-2) with (S (u-3)) by lia. cbn [repeat app tl0].
 rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Definition wipe_to ka i u l r dst :=
 forall Ktop W0 r0, Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ktop W0)) r0=[S0]^^(u-2) *> mk6 *> r ->
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) Ktop W0 r0 -[tm]->+ dst.
Lemma bare_rear ka i u l r dst : 3<=u -> wipe_to ka i u l r dst -> input ka i u l r -[tm]->+ dst.
Proof. intros U W. apply W;[repeat constructor;lia|reflexivity|exact (peel u r U)]. Qed.
Lemma start_big ka u : (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z -> 3<=u.
Proof. intro D. unfold PbK in D. rewrite !base_scale in D. pose proof (p4_Lp (P0K ka)). lia. Qed.
Theorem turn_wipe ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 wipe_to ka i u l r (facing ka i u l r) /\
 (10*lin3e93_sweep.p4 (S (P0K ka)) <= slack ka i u)%Z.
Proof.
 intros H I D.
 pose proof (p4_Lp (P0K ka)) as P. pose proof (far_room ka i H I) as F.
 unfold PbK in D. rewrite !base_scale in D.
 destruct (fresh_E ka i H ltac:(lia)) as [L E].
 destruct (fresh_bounds ka i H ltac:(lia)) as [A B].
 destruct (spill (PbK ka) (fresh ka i) (u-6) (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i))))
   (3+token ka i) (mk6 *> r) L ltac:(unfold PbK;lia) ltac:(lia) ltac:(lia))
   as (v & g & V & G & R).
 rewrite E in V,G.
 assert (J:1<=v) by (unfold sent in V;lia).
 split;[|unfold farGap in F;unfold slack;lia].
 intros Ktop W0 r0 HK HW HR.
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) Ktop W0 r0 HK HW)|].
 rewrite HR. replace (u-2) with (4+(u-6)) by lia. rewrite zeros_split.
 eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[exact R|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+v))) _
      (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 replace (3+v) with (4+Z.to_nat (bridgeGap ka i)) by (unfold bridgeGap;lia).
 rewrite zeros_split. unfold facing,suffix.
 replace (Z.to_nat (slack ka i u)) with g by (unfold slack;lia).
 apply thaw. apply birth.
Qed.
Theorem turn ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 input ka i u l r -[tm]->+ facing ka i u l r /\
 (10*lin3e93_sweep.p4 (S (P0K ka)) <= slack ka i u)%Z.
Proof.
 intros H I D. destruct (turn_wipe ka i u l r H I D) as [W Sl]. exact (conj (bare_rear ka i u l r _ (start_big ka u D) W) Sl).
Qed.
End lin3e205_turn.

Module lin3e205_collision.
Import List lin3r_rules lin3r_round lin3k_phi lin3d31_child lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e136_gap
 lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue lin3c3_marker lin3t_lang lin3e190_merge lin3e196_born lin3e197_turn lin3e205_turn
 lin3e93_sweep.
Local Open Scope nat_scope.
Lemma contact_any ka i :
 3<=ka -> i<=i0K ka ->
 exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
 forall u l r, facing ka i u l r -[tm]->* packet KE [] X l n h (suffix ka i u r).
Proof.
  intros H I. destruct (fresh_E ka (S i) H ltac:(lia)) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|].
  intros. exact (R l (suffix ka i u r)).
Qed.
Definition g3 ka i u c := Z.to_nat (slack ka i u)-c.
Definition below l n h b K := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]).
Lemma collision_from ka i u :
 3<=ka -> i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, facing ka i u l r -[tm]->*
   launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r. apply progress_evstep.
 eapply evstep_progress_trans;[apply F|].
 assert (P:1<=P0K ka) by (unfold P0K;lia).
 unfold birth_cost in C. rewrite (Vpl_head _ P) in C.
 pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
    ([S0]^^(g3 ka i u c) *> mk6 *> r) M C) as Y.
 destruct A as (_ & _ & _ & _ & _ & Z).
 rewrite frozen_ls',keyE_T,keyE_g in Y by lia.
 unfold suffix. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
 replace (Z.to_nat (slack ka i u)) with (c+g3 ka i u c) by (unfold g3;lia).
 rewrite zeros_split. exact Y.
Qed.
End lin3e205_collision.

Module lin3e205_fall.
Import lin3r_rules lin3r_round lin3w_wipe lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3c3_marker lin3e197_turn lin3e197_bounds
 lin3e93_sweep lin3e204_marker lin3e38_lvk.
Local Open Scope nat_scope.
Definition left3 p := Z.to_nat (2*p4 (S p)).
Definition spent p G := gdead p (Ew (W0 p)-Z.of_nat G).
Theorem fall p G : 10<=p -> (9*p4 (S p)<=Z.of_nat G)%Z ->
 3<=left3 p /\ (0<=spent p G)%Z /\
 forall l r, launch p l G (mk6 *> r) -[tm]->*
 lin3w_wipe.CHr l [2;left3 p] [Tp] (restE p (Ew (W0 p)-Z.of_nat G) r).
Proof.
 intros P A.
 destruct (W0_facts p ltac:(lia)) as (_ & L & B & X & _ & E).
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (first_scale p ltac:(lia)) as K. unfold gap1 in K.
 assert (D:(0<=spent p G)%Z) by (unfold spent,gdead;lia).
 split; [unfold left3;lia|]. split;[exact D|].
 assert (J:Rep (KE,[0],p,(Ew (W0 p)-Z.of_nat G)%Z) (W0 p) (N.of_nat G)).
 { split;[exact B|]. split;[exact L|]. split;[reflexivity|]. unfold Eh. cbn [hv];lia. }
 intros l r.
 destruct (death_E 0 p _ _ _ ltac:(lia) J ltac:(lia) ltac:(lia) D l 2 (mk6 *> r)) as (x & T & Y).
 rewrite cl_P in Y by (try discriminate;reflexivity).
 change (hc [0]) with 3 in Y. change (tlen (kT KE)) with 0 in Y.
 replace (left3 p) with x by (unfold left3;lia).
 rewrite Nat2N.id in T. unfold launch. rewrite X. exact T.
Qed.
End lin3e205_fall.

Module lin3e204_normal.
Import lin3r_rules lin3t_round lin3d31_child lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e196_short lin3e15_psi lin3c3_marker lin3e197_turn
 lin3c9_glue lin3e93_sweep lin3e197_span lin3e204_digits lin3e93_hd0 lin3e204_body lin3e204_room lin3e82_tok.
Local Open Scope nat_scope.
Definition back ka i x : sst := (KE,[0],PbK ka,backI (PbK ka) (atV ka i) x).
Theorem normalize ka i X n h b K c x Z j :
 3<=ka -> i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 exists W G k, Rep (back ka i x) W G /\ okG W /\ (1<=idx W)%N /\
  forall l y r,
  resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
  cfgS (back ka i x) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r).
Proof.
 intros A I ((Stop & _ & C & T & _) & D & _).
 destruct (room ka i c x A I C D) as (Q & M & P & F).
 destruct (saved _ _ _ _ _ _ _ _ Stop P T) as (U & L & E & J).
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & V).
 pose proof (p4pos (P0K ka)). rewrite <- p4_eq in H.
 unfold debit in M. unfold backI in F.
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & d & Ha & Ok & Id & Lw & EwW & Cd & R).
 pose proof (Ew_ub W) as Upper. rewrite Lw,<-p4_eq in Upper.
 rewrite <-p4_eq in EwW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EwW by lia;lia).
 subst a. exists W,(N.of_nat (x-2-d)),k. split.
 - split;[intro O;subst W;discriminate || (cbn in Lw;lia)|].
   split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,backI. cbn [hv]. rewrite Lw,<-p4_eq. pose proof (base_scale (P0K ka)). unfold PbK in *. lia.
 - split;[exact Ok|]. split;[exact Id|].
   intros l y r. rewrite J,body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> postY y r)).
Qed.
End lin3e204_normal.

Module lin3e205_four.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d27_death lin3d31_child lin3e35_kap lin3e36_res lin3e17_any
 lin3e82_word lin3e196_short lin3e196_born lin3e15_psi lin3c3_marker lin3e197_turn lin3e197_bounds lin3c9_glue lin3e93_sweep lin3d0_closure
 lin3e204_digits lin3e93_hd0 lin3e205_collision lin3e204_room lin3e204_normal lin3e204_body lin3e205_fall lin3e82_tok.
Local Open Scope nat_scope.
Definition fourth ka i : sst :=
 (KE,[0],PbK ka,(2*p4 (S (P0K ka))-2-2*atV ka i)%Z).
Lemma start4 ka i :
 3<=ka -> i<=i0K ka ->
 let x:=left3 (P0K ka) in let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z /\
 back ka i x=fourth ka i.
Proof.
 intros A B x q V. pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_room ka (S i) A ltac:(lia)). pose proof (gap_range _ _ A B).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)).
 unfold back,fourth,q,x,V,backI,atV,left3,PbK. rewrite base_scale.
 repeat split;try lia. f_equal. lia.
Qed.
Lemma single_body W x l n r : 3<=x ->
 lin3w_wipe.cfgr l n (fold_left (fun w t=>wstep t w)
   ([2;x]++lin3k_phi.stk (1::dg W)) [Tp]) r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> r).
Proof.
 intro H. rewrite fold_left_app. cbn [fold_left]. unfold lin3r_round.wstep.
 replace (x-2) with (S (x-3)) by lia.
 change (lin3w_wipe.cfgr l n (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (S (x-3))++[T1;T0])) r =
  cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(S (x-3)) *> mk6 *> r)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Theorem wake4 ka i X n h b K c :
 3<=ka -> i<=i0K ka -> opening_data ka i X n h b K c ->
 exists W G k, Rep (fourth ka i) W G /\ okG W /\ (1<=idx W)%N /\
  forall l r,
  lin3w_wipe.CHr (below l n h b K) [2;left3 (P0K ka)] [Tp] r -[tm]->*
  cfgS (fourth ka i) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> r).
Proof.
 intros A I (Stop & _ & C & T & Hstack).
 destruct (start4 ka i A I) as (Q & M & (P & F) & E4).
 rewrite <- E4. set (x:=left3 (P0K ka)) in *.
 destruct (saved _ _ _ _ _ _ _ _ Stop P T) as (U & L & E & J).
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & V).
 pose proof (p4pos (P0K ka)). rewrite <- p4_eq in H.
 unfold debit in M. unfold backI in F.
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & d & Ha & Ok & Id & Lw & EwW & Cd & R).
 pose proof (Ew_ub W) as Upper. rewrite Lw,<-p4_eq in Upper.
 rewrite <-p4_eq in EwW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EwW by lia;lia).
 subst a. exists W,(N.of_nat (x-2-d)),k. split.
 - split;[intro O;subst W;discriminate || (cbn in Lw;lia)|].
   split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,backI. cbn [hv]. rewrite Lw,<-p4_eq. pose proof (base_scale (P0K ka)). unfold PbK in *. lia.
 - split;[exact Ok|]. split;[exact Id|].
   intros l r. unfold below. rewrite lin3d27_death.CHr_ls. rewrite (app_assoc (c7toks (keyE h) b) K [0;3+n]).
   eapply evstep_trans; [exact (lin3w_wipe.resume_parent l (3+n) (c7toks (keyE h) b++K) [2;x] [Tp] r ltac:(repeat constructor;lia) Hstack eq_refl)|].
   rewrite J,single_body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> r)).
Qed.
End lin3e205_four.

Module lin3e205_arrival.
Import List lin3r_rules lin3t_round lin3d25_train lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap lin3e196_short lin3e17_val lin3e51_wake
 lin3e197_turn lin3e93_sweep lin3e204_room lin3e50_btrain lin3e205_fall lin3e205_four lin3e98_train lin3e48_abse.
Local Open Scope nat_scope.
Definition delta ka i := (2*p4 (S (P0K ka))-2-2*atV ka i)%Z.
Definition arriveV ka i := (16*absI (delta ka i) (dtsN (P0K ka))+16)%Z.
Lemma gap_even W G ka i : Rep (fourth ka i) W G -> (G mod 4<=2)%N.
Proof.
 intros (_ & _ & _ & H). unfold Eh in H. cbn [hv] in H.
 destruct (Ew4 W) as (b & M).
 pose proof (N.div_mod G 4 ltac:(lia)) as D.
 apply (f_equal Z.of_N) in D. rewrite N2Z.inj_add,N2Z.inj_mul in D.
 change (Z.of_N 4) with 4%Z in D. lia.
Qed.
Theorem arrive ka i W G : 3<=ka -> i<=i0K ka -> Rep (fourth ka i) W G ->
 exists X k, length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
  forall l n r, cfgS (fourth ka i) W l n
    ([S0]^^(N.to_nat G) *> trainR (dts (P0K ka)) (Db *> r)) -[tm]->*
  cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros H J P. pose proof (gap_even _ _ _ _ P) as M.
 destruct P as (Nw & L & _ & E). unfold Eh in E. cbn [hv] in E.
 destruct (start4 ka i H J) as (Q & R & (_ & F) & _).
 assert (D:(Ew W-Z.of_N G=delta ka i)%Z) by (unfold delta;lia).
 pose proof (p4_Lp (P0K ka)) as T.
 unfold backI,left3,PbK in F. rewrite base_scale in F.
 destruct (AnyE_dts2 (P0K ka) (Ew W-Z.of_N G)%Z G 0%Z M ltac:(lia)
     ltac:(rewrite <-p4_eq;lia)) as (HA & HB & HC).
 destruct (abs_anyC [0] ltac:(repeat constructor) (dtsN (P0K ka)) _ _ Nw HA)
     as (Y & j & LY & EY & _ & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro K;rewrite K in LY;cbn in LY;(clear - L LY Q T;lia)) HC ltac:(clear - EY HB T;lia))
     as (X & k & LX & EX & B).
 exists X,(k+j). split;[unfold PbK in *;(clear - L LX LY;lia)|].
 split;[unfold arriveV; rewrite EX,EY,D;reflexivity|].
 intros l n r. rewrite <- dts_dtsN.
 eapply evstep_trans;[exact (A l n (Db *> r))|].
 replace (3*(k+j)+n) with (3*k+(3*j+n)) by (clear;lia). apply B.
Qed.
End lin3e205_arrival.

Module lin3e205_pair.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e17_any
 lin3e82_word lin3e196_born lin3c3_marker lin3e51_wake lin3e93_sweep lin3e205_turn lin3e205_collision lin3e204_marker lin3e205_fall lin3e205_four
 lin3e205_arrival.
Local Open Scope nat_scope.
Definition gap4 ka i u c := Z.to_nat (spent (P0K ka) (g3 ka i u c)).
Definition arrival4 ka i u c X n l r :=
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^(gap4 ka i u c) *> mk6 *> r).
Theorem pair_from ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, facing ka i u l r -[tm]->* arrival4 ka i u c X n l r.
Proof.
 intros H J U.
 destruct (collision_from ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 intros l r. eapply evstep_trans;[apply C|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity.
Qed.
Theorem pair_wipe ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, wipe_to ka i u l r (arrival4 ka i u c X n l r).
Proof.
 intros H J U. destruct (pair_from ka i u H J U) as (c & X & n & C & M & L & E & P).
 exists c,X,n. repeat (split;[assumption|]). intros l r Kt W0 r0 A B D.
 eapply progress_evstep_trans;[exact (proj1 (turn_wipe ka i u l r H J U) Kt W0 r0 A B D)|apply P].
Qed.
Theorem pair ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J U. destruct (pair_wipe ka i u H J U) as (c & X & n & C & M & L & E & P).
 exists c,X,n. repeat (split;[assumption|]). intros l r. exact (bare_rear ka i u l r _ (start_big ka u U) (P l r)).
Qed.
Definition residual m (irr:bool) L :=
 let i:=if irr then 1 else 0 in
 resN L (List.map (lin3e78_old.chk (S m+2)) (seq (i+4) (cntA m irr-4))).
Lemma next m (irr:bool) L u r :
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 lin3w_wipe.CHr (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2)))) [2;u] [Tp] r =
 input ka (S (S i)) u (residual m irr L) r.
Proof.
 intros ka i. unfold residual,input. fold i ka.
 assert (M:4<=cntA m irr) by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m),irr;lia).
 replace (cntA m irr-2) with (S (S (cntA m irr-4))) by lia.
 replace (i+4) with (S (S (S (S i)))) by lia. reflexivity.
Qed.
End lin3e205_pair.

Module lin3e208_gaps.
Import lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap lin3e196_spill lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e205_turn
 lin3e205_collision lin3e38_lvk lin3e205_fall lin3e204_end lin3e205_pair.
Local Open Scope nat_scope.
Lemma before_train ka i u c :
 3<=ka -> i<=i0K ka -> c<=4 ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (11<=Z.of_nat (gap4 ka i u c)<=1000*p4 (S (P0K ka)))%Z.
Proof.
 intros H J C [D B].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) D)) as A.
 pose proof (fresh_bounds ka i H ltac:(lia)) as F.
 assert (U: (10*p4 (S (P0K ka))-4<=Z.of_nat (g3 ka i u c)<=60*p4 (S (P0K ka)))%Z).
 { unfold g3. unfold slack,costE in *. lia. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 destruct (W0_facts (P0K ka) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le (P0K ka) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (first_scale (P0K ka) ltac:(lia)) as K. unfold gap1 in K.
 unfold gap4,spent,gdead. lia.
Qed.
Definition beyondDb ka i x y := Z.to_nat (gdead (S (PbK ka)) (endI ka i x y)).
End lin3e208_gaps.

Module lin3e209_supply.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e196_short lin3e197_turn lin3e93_sweep lin3e204_marker lin3e204_room lin3e38_lvk
 lin3e204_end lin3e208_marker lin3e116_abs lin3e208_gaps lin3e203_ret.
Local Open Scope nat_scope.
Definition tsize p := 3+(S p+S (2*p+3)).
Definition payDb p := 32*(S p+S (2*p+3))+72.
Definition markV p I := (64*trv (S p) (I1of (shift0 I) p)+152)%Z.
Lemma grown p I : 10<=p -> (1000*p4 (S p)<=I)%Z ->
 (12*Z.of_nat (tsize p) + Z.of_nat (payDb p) <= markV p I)%Z.
Proof.
 intros H A. unfold markV,tsize,payDb.
 pose proof (trv_closed (S p) (I1of (shift0 I) p)) as T.
 replace (16^Z.of_nat (S p))%Z with (4^Z.of_nat (S p)*4^Z.of_nat (S p))%Z in T
  by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as B.
 rewrite p4_eq in A.
 set (z:=(4^Z.of_nat (S p))%Z) in *.
 assert (K:(z<=I1of (shift0 I) p)%Z).
 { unfold I1of,shift0. rewrite (p4S (S p)). fold z. destruct (Nat.even (bres I));lia. }
 pose proof (Z.mul_le_mono_nonneg_l z _ z ltac:(lia) K). pose proof (Z.mul_nonneg_nonneg z z ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma supply ka i x y :
 3<=ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka)) <= Z.of_nat y)%Z ->
 (power (tsize (P0K ka)) + Z.of_nat (payDb (P0K ka)) <= Z.of_nat (beyondDb ka i x y))%Z.
Proof.
 intros H A B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (PbK ka)) as L.
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as T. rewrite <-p4_eq in T.
 unfold beyondDb,gdead,endI,postI,backI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 assert (Q: (16*p4 (S (PbK ka)) <= power (tsize (P0K ka)))%Z).
 { replace (16*p4 (S (PbK ka)))%Z with (p4 (S (S (S (PbK ka))))) by (rewrite !base_scale;lia).
   rewrite p4_eq. unfold power,tsize,PbK. apply Z.pow_le_mono_r;lia. }
 unfold PbK,payDb in *. lia.
Qed.
End lin3e209_supply.

Module lin3e208_value.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e17_val lin3e197_turn lin3e93_sweep lin3e204_room lin3e38_lvk lin3e205_fall lin3e205_four
 lin3e48_abse lin3e205_arrival lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e91_irr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma amplification p V : (10<=p)%nat -> p4 p <= V ->
  2000 * p4 (S p) <= 16 * absI V (dtsN p) + 16.
Proof.
 intros H A. rewrite absI_aff,dtsN_length. pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite !p4_eq in *. rewrite p4S.
 assert (B:4^Z.of_nat 10 <= 4^Z.of_nat p) by (apply Z.pow_le_mono_r;lia).
 change (4^Z.of_nat 10) with 1048576 in B.
 revert A D B. generalize (4^Z.of_nat p) (absI 0 (dtsN p)). clear.
 intros z b A D B. pose proof (Z.mul_le_mono_nonneg_l z V z ltac:(lia) A).
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) B). lia.
Qed.
Lemma high_value ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 2000*p4 (S (P0K ka)) <= arriveV ka i.
Proof.
 intros H J. destruct (start4 ka i H J) as (_ & _ & (_ & F) & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (P0K ka)).
 unfold arriveV. apply amplification; [lia|].
 unfold backI,PbK,left3 in F. rewrite base_scale in F.
 unfold delta. lia.
Qed.
Lemma easy_train p (I:Z) (g:N) :
 (10<=p)%nat -> 1000*p4 (S p) <= I -> I + 11 <= p4 (S (2*p+3)) ->
 32 * Z.of_nat (S p + S (2*p+3)) + 72 <= Z.of_N g ->
 vobj (K1,[0%nat],(2*p+3)%nat,I) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S (2*p+3)))%nat,64 * trv (S p) (I1of (shift0 I) p) + 152 - Z.of_N g).
Proof.
 intros H A B G.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as T.
 rewrite p4_eq in A.
 apply absorb_T;[apply all_first;try lia;rewrite p4S;lia| |exact G].
 unfold I1of,shift0. rewrite p4_eq,(p4S (S p)).
 destruct (Nat.even (bres I)); lia.
Qed.
End lin3e208_value.

Module lin3e209_drop.
Import lin3e35_kap lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e203_ret lin3e209_supply.
Local Open Scope nat_scope.
Definition afterV ka i x y u c :=
 let p:=P0K ka in let a:=S (S i) in
 let I:=(arriveV ka a-Z.of_nat (gap4 ka a u c))%Z in
 remains (tsize p) (markV p I) (beyondDb ka i x y).
End lin3e209_drop.

Module lin3e356_width.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3d27_death lin3e13_turn lin3e16_res lin3e78_old lin3b1_jump lin3e82_word
 lin3e107_cfold lin3c3_marker lin3e205_pair lin3e106_width lin3e107_cons lin3e205_turn lin3e93_sweep.
Local Open Scope nat_scope.
Definition packetK (ch:nat*list ps) := chK (snd ch)++[0;fst ch].
Definition pair_width ka i :=
 lsLen (packetK (lin3e78_old.chk ka i))+lsLen (packetK (lin3e78_old.chk ka (S i))).
Lemma unpack_pair ka i u l r :
 input ka i u l r = lin3w_wipe.CHr l
  ([2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))) [Tp] r.
Proof.
 unfold input. destruct (lin3e78_old.chk ka i) as [n W].
 destruct (lin3e78_old.chk ka (S i)) as [m Y].
 cbn [resN packetK fst snd].
 rewrite <- (pass_chunk l m _ Y eq_refl),<- (pass_chunk _ n _ W eq_refl).
 rewrite !lin3d27_death.CHr_ls. unfold packetK. rewrite !app_assoc. reflexivity.
Qed.
Lemma arrival_width ka i u c X n :
 (forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r) ->
 n+cl K1 [0] X+gap4 ka i u c+3=u+pair_width ka i.
Proof.
 intro A.
 set (K:=[2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 set (B:=tc t1++[S0]^^(gap4 ka i u c)++mk6).
 assert (R:forall l r,
  lf C (lsL K) ([S1;S0]++rsL [Tp]++[]) l r -[tm]->*
  lf C ([S0;S0]++[S1]^^n) ([S1;S0]++rsL (regP [0] X)++B) l r).
 { intros l r. rewrite <-CHr_lf,<-cfgR_lf. unfold K,B.
   rewrite <-unpack_pair,!Str_app_assoc. apply progress_evstep. exact (A l r). }
 apply width_cons in R. unfold K,B in R.
 rewrite lsL_len,!lsLen_app,!length_app,!len_p1,!rsL_len in R.
 change (rl [Tp]) with 1 in R. change (length mk6) with 6 in R.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [lsLen length] in R. lia.
Qed.
End lin3e356_width.

Module lin3e356_saved.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e107_cfold lin3e196_short lin3e190_merge lin3c3_marker lin3s7_blk lin3d0_closure
 lin3e197_span lin3e204_marker lin3e204_body lin3e136_gap lin3e107_cons lin3e93_sweep.
Local Open Scope nat_scope.
Lemma normal_sum W x U n k G :
 3<=x ->
 (forall l y r,
  resume l (lin3k_phi.stk (1::dg U)) (3+n) x y r -[tm]->*
  cfgK KE [0] W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r)) ->
 3*k+(3+n)+cl KE [0] W + N.to_nat G = 3+n+rl (enc (2::dg U))+(x-2).
Proof.
 intros X R.
 assert (T:forall l r,
   cfgR l (3+n) (enc (2::dg U)) (([S0]^^(x-2) ++ mk6 ++ [S0]^^1 ++ mk6) *> r) -[tm]->*
   cfgR l (3*k+(3+n)) (regP [0] W) ((tc tE ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^1 ++ mk6) *> r)).
 { intros l r. specialize (R l 3 r). rewrite body,post_split in R by lia.
   rewrite !Str_app_assoc. exact R. }
 apply conserve_R in T. rewrite !length_app,!len_p1 in T.
 change (cl KE [0] W) with (rl (regP [0] W)+length (tc tE)). change Sym with sym in *. lia.
Qed.
Lemma saved_width q V B X n h U :
 stopped q V B X n h -> length U=S q ->
 (cellsW U=cellsW X+N.of_nat h)%N ->
 3+n+rl (enc (2::dg U))=B+6.
Proof.
 intros (_ & LX & _ & _ & Full & _) L C.
 unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
 cbn [hc tlen kT tc length] in Full.
 change (3+n+(5+rl (enc (dg U)))=B+6). rewrite rl_dg,L. lia.
Qed.
End lin3e356_saved.

Module lin3e480_early.
Import String lin3e36_res lin3e36_resK lin3e35_kap lin3e35_hcr lin3e137_cnt.
Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma fits_open ka : 4<=ka -> 4<=i0K ka /\ fitsK ka 9.
Proof.
 intro K. pose proof (PZ ka ltac:(lia)).
 pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
 pose proof (pow4_lin ka). pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). unfold fitsK,i0K,PbK. lia.
Qed.
Lemma align_open ka : 4<=ka ->
 (exists a, i0K ka+a=6) <-> ka<=9.
Proof.
 intro K. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)).
 split;[intros [a A];lia|intro;exists (6-(ka/2+2));lia].
Qed.
End lin3e480_early.

Module lin3e293_walk.
Import lin3c3_marker lin3e197_span.
Definition afterWord (o:bool) e :=
 if o then lin3e52_even.fzV e 0inf
 else mk6 *> lin3e197_span.behind e 0 0inf.
End lin3e293_walk.
