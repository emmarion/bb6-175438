From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc
 e115_to_e362_gate e12_to_e17_bval e17_to_f74_low e27_to_e28_merge e27_to_xv8_fall e35_to_e702_cancel e36_to_e78_old e39_to_e365_tight e83_to_e89_tokj
 e89_to_e701_range e92_to_e509_factor.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e35_kap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r13_psi lin3e17_val lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_res lin3e9_unit lin3e9_inv.
Import lin3e36_res lin3e78_old lin3e36_resK lin3e16_res lin3e13_turn lin3e9_unit lin3e9_inv lin3e83_law lin3r19_jump lin3e89_pop lin3e89_climb
 lin3e92_crossz lin3e92_climb lin3e20_asc lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg.
Import lin3e27_merge lin3e35_size lin3e92_inv lin3e94_reg lin3e28_merge lin3e28_free lin3e104_cst lin3e212_cost lin3e115_entry.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition walkS l Bs (aw:N) (Rr:side) :=
  ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat aw) *> Rr.
Definition trainS P g R := trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> R).
Definition merged ka a l g R rho n :=
 let P := PK ka in
 cfgR (ls l (btoks [Z.to_N (tok1 ka (i6K ka a))])) (N.to_nat n)
  (enc (fst (phiFN (FE (PEof P) tE) rho))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> R).
Definition demand P rho := usedFN (FE (PEof P) tE) rho rho.
Definition debit P r := 128 * 4 ^ Z.of_nat P * r + PEc (S P) (KR P) true - psi (FE (PEof P) tE) 0.
Section E2.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P := (PK ka).
Notation ck i := (chk ka i).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Lemma walkS_chr l Bs aw Rr k : N.to_nat aw = S (S k) ->
  walkS l Bs aw Rr = lin3w_wipe.CHr l (btoks Bs) (repeat Tp (S k)) Rr.
Proof. intro E. unfold walkS, lin3w_wipe.CHr. rewrite E, lin3d40_hp.rs_rep. reflexivity. Qed.
Theorem frontS a l X0 Gx Rr (g : nat) : (a + 4 <= nn)%nat ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> (2 <= X0)%N ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  let i := (i0K ka + (a + 2))%nat in
  valOK ka i 2 -> capK ka <= tokJ ka i 2 -> (4096 <= Gx)%N ->
  let r := remT ka i 2 in
  let s1 := exS P (Z.to_N r) in let n1 := exN P (Z.to_N r) in
  0 <= r /\ (s1 <= 2 * LpN (S P))%N /\ Z.of_N (6 + 3 * s1 + n1) = tokJ ka i 2 /\ Z.of_N (bOf (S P) s1) = KR P - 4 * r /\
  3 * r = KR P + 6 - tokJ ka i 2 /\
  walkS (resN l [ck i; ck (S i)]) [X0] (Gx + 2) Rr -[tm]->+ Arr l [Z.to_N (tok1 ka i)] P s1 n1 (Gx - 4) Rr.
Proof.
  intros Ha EX0 HX0 EX i Hv Hc HGx r s1 n1.
  destruct (arr_vals ka nn (a + 2) Hk Hfit ltac:(lia)) as (sf & nf & Es1 & En1 & Hsf & Eb & Et). fold i in Et.
  set (r' := Z.of_nat g - Z.of_N (bOf (S P) sf)).
  assert (Er : 15 * r' = 15 * Z.of_nat g - bA15 ka (a + 2)) by (unfold r'; lia).
  pose proof (first_rem ka nn a X0 g r' Hk Hfit Ha EX0 EX Er) as E2. fold i in E2.
  assert (HeO : expOK i 2) by (unfold expOK, valOK in *; lia).
  pose proof (tok_div3 ka Hk i 2 (le_n 2) HeO) as E3. fold r in E3.
  assert (Err : r' = r) by lia.
  destruct (land_reg ka Hk i 2 (le_n 2) Hv Hc r' E2) as [Hr0 HL].
  assert (Hb : (bOf (S P) sf <= N.of_nat g)%N) by lia.
  assert (EN : (N.of_nat g - bOf (S P) sf)%N = Z.to_N r') by lia.
  rewrite <- EN in HL.
  pose proof (e9_unit P HP sf nf (N.of_nat g) Gx l Rr Hsf Hb HL HGx) as U. cbv zeta in U. rewrite EN, Err in U.
  fold s1 n1 in U. destruct U as (Hs1 & _ & HU & HbO & Run2). rewrite Z2N.id in HU, HbO by lia.
  pose proof (KR_KU P HP) as EKU.
  split; [lia|]. split; [exact Hs1|]. split; [lia|]. split; [exact HbO|]. split; [lia|].
  set (k := N.to_nat Gx).
  assert (Ek : N.to_nat (Gx + 2) = S (S k)) by (unfold k; lia).
  rewrite (walkS_chr _ _ _ _ k Ek).
  pose proof (e13_trail [] X0 [] (repeat Tp (S k)) Rr (Forall_nil _) eq_refl ltac:(repeat constructor; exact HX0)) as HR.
  assert (HR' : rs (tl0 (lin3w_episodes.fw (btoks [X0]) (repeat Tp (S k)))) Rr =
                [S0]^^(N.to_nat (X0 - 2)) *> ([S1]^^6 *> [S0]^^k *> Rr)).
  { rewrite <- (lin3d40_hp.rs_rep k Rr). exact HR. }
  pose proof (pop_arr ka nn (a + 2) l (btoks [X0]) (repeat Tp (S k)) Rr (N.to_nat (X0 - 2)) g _ Hk Hfit ltac:(clear - Ha;lia)
                (btoks_ge2 [X0] ltac:(repeat constructor; exact HX0)) eq_refl HR' ltac:(clear - EN EX HX0 r';lia)) as Run.
  fold i in Run. rewrite Es1, En1 in Run. replace (2 * P0K ka + 3)%nat with (S P) in Run by (unfold PK; lia).
  replace (Z.to_nat (Z.of_N nf)) with (N.to_nat nf) in Run by (clear - EN r';lia). replace (Z.to_nat (Z.of_N sf)) with (N.to_nat sf) in Run by lia.
  eapply progress_evstep_trans; [exact Run|].
  rewrite Nat2N.id in Run2. unfold Arr. cbn [btoks flat_map app].
  replace (N.to_nat (Z.to_N (tok1 ka i))) with (6 + 3 * N.to_nat sf + N.to_nat nf)%nat by (rewrite <- Et; (clear - EN r';lia)).
  exact Run2.
Qed.
Theorem reach_merge a l X0 Rr (g : nat) (gA : N) (jw : nat) (c6 : Z) : (a + 4 <= nn)%nat ->
  Z.of_N X0 = tok1 ka (i0K ka + a) -> (2 <= X0)%N ->
  Z.of_N X0 - 2 = Z.of_nat g + roomK ka (a + 2) ->
  let i := (i0K ka + (a + 2))%nat in
  valOK ka i 2 -> capK ka <= tokJ ka i 2 -> bandT ka i 2 -> (4100 <= gA)%N ->
  remT ka i 2 mod 4 ^ Z.of_nat (S jw) = c6 ->
  mwin true P (ka + 4) jw (Z.to_N ((12 * Z.of_nat P + 16 + 4 * c6) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists rhoE nE,
    (rhoE < LpN (PEof P))%N /\
    4 ^ Z.of_nat (PEof P) < Z.of_N (demand P rhoE) /\
    Z.of_N (demand P rhoE) = debit P (remT ka i 2) /\
    3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat P + 1) * remT ka i 2 + OGc (S P) (KR P) true /\
    walkS (resN l [ck i;ck (S i)]) [X0] (N.of_nat (6*Lp P+2)) (trainS P gA Rr) -[tm]->+
    merged ka a l gA Rr rhoE nE.
Proof.
  intros Ha EX0 HX0 EX i Hv Hc Hband Hg Hrs Hmw.
  pose proof (hl_K ka Hk) as HL.
  assert (HGx : (4096 <= 6 * LpN P)%N) by lia.
  destruct (frontS a l X0 (6 * LpN P) (trainS P gA Rr) g Ha EX0 HX0 EX Hv Hc HGx) as (Hr0 & Hs1 & HU & HbO & E3 & Run).
  fold i in Hr0, Hs1, HU, HbO, E3, Run.
  set (r := remT ka i 2) in *. set (s1 := exS P (Z.to_N r)) in *. set (n1 := exN P (Z.to_N r)) in *.
  assert (HU' : 3 * Z.of_N s1 + Z.of_N n1 = KR P - 3 * r) by (clear - E3 HP HU Hrs i n1 r s1;lia).
  pose proof (hhbc_K ka Hk) as Hh. pose proof (D0_K ka Hk) as ED.
  assert (Hb4 : 4 * r <= 4 ^ Z.of_nat P - (12 * Z.of_nat P + 16)) by (unfold bandT in Hband; (clear - HGx HP HU HU' Hband Hrs i n1 r s1;lia)).
  assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4 * r).
  { revert Hh Hb4.
    generalize (psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P))), (4 ^ Z.of_nat P), (KR P).
    intros. clear - HGx HP Hb4 Hh Hrs r;lia. }
  assert (S3 : 0 <= 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) + 4 * r <= 4 ^ Z.of_nat P) by (rewrite ED; (clear - HGx HP Hb4 Hr0 Hrs r;lia)).
  fold r in Hrs.
  assert (Hwin' : mwin true P (ka + 4) jw (Z.to_N ((2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) + 4 * c6) mod 4 ^ Z.of_nat (S (S jw)))) = true)
    by (rewrite ED; exact Hmw).
  destruct (mergeB_trail true P (ka + 4) jw s1 n1 (KR P) r c6 Hs1 HbO HU' S1 (band6 _ _ S3) Hrs Hwin') as (PE1 & rhoE & nE & EM & EP & OG & PEv).
  cbv zeta in EP, PEv. replace (2 * S P + 2)%nat with (PEof P) in EP by (unfold PEof; (clear;lia)). subst PE1.
  destruct (lin3e17_valb.mergeB_ok (S P) s1 n1 _ _ (PEof P) rhoE nE 4100 0inf 0inf EM ltac:(clear;lia)) as (_ & HrE & _).
  assert (EU:Z.of_N (demand P rhoE) = debit P r).
  { unfold demand,debit. rewrite (used_psi (FE (PEof P) tE) rhoE rhoE (or_introl eq_refl)
      ltac:(change (maxSN (FE (PEof P) tE)) with (LpN (PEof P)-1)%N; clear - HrE;lia) ltac:(clear;lia)).
    rewrite N.sub_diag,PEv. reflexivity. }
  exists rhoE,nE. split;[exact HrE|]. split.
  { rewrite EU. exact (merge_floor P (szPL ka 0 Hk) r Hr0). }
  split;[exact EU|]. split;[exact OG|].
  replace (N.of_nat (6 * Lp P + 2)) with (6 * LpN P + 2)%N by (rewrite LpN_eq; (clear;lia)).
  eapply progress_trans;[exact Run|].
  exact (proj2 (proj2 (lin3e17_valb.mergeB_ok (S P) s1 n1 _ _ (PEof P) rhoE nE gA
     (ls l (btoks [Z.to_N (tok1 ka i)])) Rr EM Hg))).
Qed.
End E2.
