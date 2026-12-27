From L3 Require Import b2_to_e25_far2 e19_to_e21_chk e26_to_e485_digits e27_to_xv8_fall e33_to_e115_p10 e35_to_e702_cancel e36_to_e78_old
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From BusyCoq Require BB62 TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e35_kap lin3e36_deb.
Import lin3r_rules lin3b2_rle lin3e35_kap lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_res lin3e9_unit.
Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e9_unit lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e26_step lin3e30_gen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg.
Import lin3e35_size lin3e37_lean lin3e92_inv lin3e33_trunc lin3e94_reg.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma firstn_seq94 : forall m s n, (m <= n)%nat -> firstn m (seq s n) = seq s m.
Proof. induction m as [|m IH]; intros s n H; [reflexivity|]. destruct n as [|n]; [lia|]. cbn [seq firstn]. f_equal. apply IH. lia. Qed.
Lemma skipn_seq94 : forall m s n, skipn m (seq s n) = seq (s + m) (n - m).
Proof.
  induction m as [|m IH]; intros s n; [cbn [skipn]; f_equal; lia|]. destruct n as [|n]; [reflexivity|].
  cbn [seq skipn]. rewrite IH. f_equal; lia.
Qed.
Lemma firstn_rzT ka i n m : (m <= n)%nat -> firstn m (rzT ka i n) = rzT ka i m.
Proof. intro H. unfold rzT. rewrite firstn_map, firstn_seq94 by exact H. reflexivity. Qed.
Lemma skipn_rzT ka i n m : skipn m (rzT ka i n) = map (remT ka i) (seq (2 + m) (n - m)).
Proof. unfold rzT. rewrite skipn_map, skipn_seq94. reflexivity. Qed.
Lemma nth_rzT ka i n m : (m < n)%nat -> nth m (rzT ka i n) 0 = remT ka i (m + 2).
Proof.
  intro H. unfold rzT. rewrite (nth_indep _ 0 (remT ka i 0)) by (rewrite length_map, length_seq; exact H).
  rewrite map_nth, seq_nth by exact H. f_equal. lia.
Qed.
Section T.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0v := (P0K ka).
Notation dv := (dK ka).
Notation G0v := (G0K ka).
Notation kcv := (lin3e36_res.kcK ka).
Notation rhoK a := (Z.of_nat (rk P0v dv G0v a)).
Notation cr := (crK ka).
Notation K := (KKv ka).
Notation c1v := (c1Z P0v dv kcv).
Notation kpv := (kpZ P0v kcv).
Notation InvSK := (InvS P0v (hK ka) (clK ka) c1v kpv kcv cr).
Definition obj : Type := (N * list N)%type.
Definition objT (i n m : nat) (Gx : N) : obj :=
  (Z.to_N ((14 - tokJ ka (i + 2) (m + 3)) / 3), map (fun j => Z.to_N (tokJ ka i j - 2)) (seq (m + 3) (n - S m)) ++ [Gx]).
Definition TrS (a n : nat) (Gx : N) (objs : list obj) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  InvSK (rhoK (a - 4)) (rhoK (a - 2)) (rzT ka (i0K ka + (a - 2)) n, Gx, objs) R l cf.
Lemma K14 : K + 6 - 3 * UKKv ka = 14.
Proof. rewrite (KR_K ka Hk), (UK_K ka Hk). ring. Qed.
Theorem trunc_step a n m Gx objs R lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m < n)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (n + 1) -> capK ka <= tokJ ka (i + 2) (m + 2) -> tokJ ka (i + 2) (m + 3) <= 14 ->
  TrS a n Gx objs R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrS (a + 2) (m + 1) (L6K ka) (objT i n m Gx :: objs) R lb cf'.
Proof.
  intros Ha Hm2 Hm i He Hcap Hpl HI. unfold TrS in HI. fold i in HI.
  pose proof (ResOK_K ka nn Hk Hfit 1 a Ha ltac:(lia)) as HRes.
  cbn [chks] in HRes, HI. unfold chk6 in HRes, HI. cbn [resS26] in HI.
  assert (HP0 : (2 <= P0v)%nat) by (pose proof (P0_ge ka Hk); lia).
  assert (He1 : expOK i (m + 1)) by (unfold expOK in *; lia).
  assert (He2 : expOK i (m + 2)) by (unfold expOK in *; lia).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(lia) He3) as D3. pose proof K14 as E14.
  assert (ERe : reOf cr (remT ka i (m + 2)) = remT ka (i + 2) (m + 3)).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). f_equal. lia. }
  assert (HO : okT cr (UKKv ka) (AP (PK ka)) m (rzT ka i n, Gx, objs) = true).
  { unfold okT. rewrite rzT_len, (firstn_rzT ka i n m ltac:(lia)), (rzT_last ka i m ltac:(lia)), (nth_rzT ka i n m ltac:(lia)), ERe.
    apply andb_true_intro. split; [apply andb_true_intro; split; [apply andb_true_intro; split|]|].
    - apply Nat.leb_le. lia.
    - apply Nat.ltb_lt. lia.
    - apply Z.leb_le. apply (cap26_closed ka Hk i (m + 1) ltac:(lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap.
    - apply Z.leb_le. lia. }
  destruct (e33_step P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) (hcr0_K ka Hk) K (UKKv ka) (AP (PK ka)) (L6K ka) eq_refl eq_refl eq_refl eq_refl
              _ _ _ _ _ _ _ _ lb _ _ _ R cf m HRes HI HO) as (cf' & Run & HI').
  exists cf'. split; [exact Run|].
  unfold TrS. replace (a + 2 - 4)%nat with (a - 2)%nat by lia. replace (a + 2 - 2)%nat with a by lia.
  replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; lia).
  unfold nxtT in HI'. rewrite (firstn_rzT ka i n m ltac:(lia)), (nx_grow ka Hk i m ltac:(lia) He1) in HI'.
  rewrite (nth_rzT ka i n m ltac:(clear - Hm;lia)), ERe, (skipn_rzT ka i n (S m)), map_map in HI'.
  replace (Z.to_N (remT ka (i + 2) (m + 3) - UKKv ka)) with (Z.to_N ((14 - tokJ ka (i + 2) (m + 3)) / 3)) in HI'.
  2:{ f_equal. replace (14 - tokJ ka (i + 2) (m + 3)) with ((remT ka (i + 2) (m + 3) - UKKv ka) * 3) by lia. apply Z.div_mul. lia. }
  unfold objT. replace (m + 3)%nat with (2 + S m)%nat at 2 by lia.
  erewrite (map_ext_in (fun j => Z.to_N (tokJ ka i j - 2))); [exact HI'|].
  intros j Hj. apply in_seq in Hj. cbv beta. f_equal.
  pose proof (tok_div3 ka Hk i j ltac:(clear - Ha Hj Hm;lia) ltac:(unfold expOK in *; (clear - Ha He He3 Hj Hm i;lia))). lia.
Qed.
End T.
