From BusyCoq Require TM.
From L3 Require lin3d25_window lin3s13_konst lin3s2_train lin3s9_uo.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3d26_debris lin3e4_memo lin3d25_comp lin3e23_body lin3e23_seq lin3e25_body lin3e0_fastphi lin3m3_reent lin3e55_chk lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition cstF (p : nat) : cst :=
  Build_cst (lin3s9_uo.UoQ (S p)) (lin3s9_uo.UoQ p) (lin3s13_konst.cAN13 (S p)) (lin3s13_konst.cAN13 p)
            (lin3s13_konst.TN13 (S p)) (lin3s13_konst.TN13 p) (lin3s13_konst.KdF13 p).
Lemma cstF_ok p : cstOK p (cstF p) = true.
Proof. unfold cstOK, cstF. cbn [cUA cUB cCA cCB cTA cTB cKd]. rewrite !Z.eqb_refl. reflexivity. Qed.
Section K.
Variables (p : nat) (c : cst).
Local Open Scope Z_scope.
Fixpoint kStop (fuel : nat) (a b : Z) (k : nat) : nat :=
  match fuel with
  | O => k
  | S f => let a' := stA p c a b in let b' := stB p c b a' in
           if mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
              (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * a') && (1 <=? WA p - cCA c - 3 * a)
           then kStop f a' b' (S k) else k
  end.
Lemma kStop_spec fuel : forall a b k, exists n, kStop fuel a b k = (k + n)%nat /\ affL p c n a b = true.
Proof.
  induction fuel as [|f IH]; intros a b k.
  - exists O. split; [cbn [kStop]; lia|reflexivity].
  - cbn [kStop]. cbv zeta.
    destruct (mok (cUA c) (cTA c) a (stA p c a b) && mok (cUB c) (cTB c) b (stB p c b (stA p c a b)) &&
              (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * stA p c a b) && (1 <=? WA p - cCA c - 3 * a))%bool eqn:E.
    + destruct (IH (stA p c a b) (stB p c b (stA p c a b)) (S k)) as [n [E1 E2]].
      exists (S n). split; [lia|]. cbn [affL]. cbv zeta. rewrite E, E2. reflexivity.
    + exists O. split; [lia|reflexivity].
Qed.
End K.
Definition kStopF (p : nat) (c : cst) (gA gB : Z) : nat := kStop p c p (gA - cUA c)%Z (gB - cUB c)%Z 0.
Lemma kStop_affL p c gA gB : affL p c (kStopF p c gA gB) (gA - cUA c)%Z (gB - cUB c)%Z = true.
Proof.
  unfold kStopF. destruct (kStop_spec p c p (gA - cUA c)%Z (gB - cUB c)%Z 0) as [n [E1 E2]].
  rewrite E1. exact E2.
Qed.
Section Deb.
Variables (p : nat) (c : cst) (gA gB : Z).
Local Open Scope Z_scope.
Definition tkZ (a : Z) : N := Z.to_N (WA p - cCA c - 3 * a + 2).
Definition tokA (i : nat) : N := tkZ (zA p c gA gB i).
Fixpoint debR (k : nat) : list N := match k with O => [] | S k' => 2%N :: tokA k' :: debR k' end.
Fixpoint debGo (n : nat) (a b : Z) (acc : list N) : list N :=
  match n with
  | O => acc
  | S n' => let a' := stA p c a b in debGo n' a' (stB p c b a') (2%N :: tkZ a :: acc)
  end.
Definition deb (k : nat) : list N := debGo k (gA - cUA c) (gB - cUB c) [].
Lemma debGo_spec n : forall i, debGo n (zA p c gA gB i) (zB p c gA gB i) (debR i) = debR (i + n).
Proof.
  induction n as [|n IH]; intro i.
  - cbn [debGo]. rewrite Nat.add_0_r. reflexivity.
  - cbn [debGo]. cbv zeta. rewrite <- zA_S, <- zB_S.
    change (2%N :: tkZ (zA p c gA gB i) :: debR i) with (debR (S i)).
    rewrite (IH (S i)). f_equal. lia.
Qed.
Lemma deb_eq k : deb k = debR k.
Proof. exact (debGo_spec k O). Qed.
Lemma deb_S k : deb (S k) = 2%N :: tokA k :: deb k.
Proof. rewrite !deb_eq. reflexivity. Qed.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA.
Hypothesis HgB : 0 <= gB.
Hypothesis HC : cstOK p c = true.
Lemma dstk_snoc A m : dstk (A ++ [m]) = [2; 3 + m]%nat ++ dstk A.
Proof. induction A as [|a A IH]; cbn [app dstk]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Theorem deb_dstk k : affL p c k (gA - cUA c) (gB - cUB c) = true ->
  map N.to_nat (deb k) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 k)).
Proof.
  intro HL.
  assert (HAff : forall i, (i < k)%nat -> affOK p c gA gB i = true).
  { intros i Hi. apply (affL_ok p c gA gB Hp k O HL). lia. }
  pose proof (z_eq p c gA gB Hp HgA HgB HC k HAff) as HZ.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (G : forall j, (j <= k)%nat -> map N.to_nat (deb j) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 j))).
  { induction j as [|j IH]; intro Hj; [reflexivity|].
    rewrite seq_S, map_app. cbn [map Nat.add]. rewrite dstk_snoc, deb_S. cbn [map app]. rewrite (IH ltac:(lia)).
    f_equal. f_equal.
    destruct (HZ j ltac:(lia)) as [E1 _].
    destruct (affOK_ok p c gA gB j (HAff j ltac:(lia))) as (_ & _ & _ & _ & A5).
    pose proof (mmem_S (S p) (eA p (Z.to_nat gA) (Z.to_nat gB) j)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5).
    rewrite <- E1 in HM at 1. unfold tokA, tkZ. fold (mA p (Z.to_nat gA) (Z.to_nat gB) j) in HM. lia. }
  exact (G k (le_n k)).
Qed.
End Deb.
Record Par := mkPar { ptp : N; pnB : nat; pnA : nat }.
Section Map.
Variables (par : Par) (l : Lv).
Local Open Scope Z_scope.
Definition kOf : nat := kStopF (lp l) (lc l) (lgA l) (lgB l).
Definition isRe : bool :=
  match reentChk (S (lp l)) (GsF (lp l) (lc l) kOf (lgA l) (lgB l)) (6 * LpF (lp l)) (6 * LpF (lp l - 1)) with
  | Some _ => true | None => false end.
Definition reTok : N :=
  Z.to_N (3 + mRzF (lp l) (Z.of_N (GsF (lp l) (lc l) kOf (lgA l) (lgB l)) - lin3d25_window.UoN (S (lp l)))).
Definition reToks : list N := if isRe then [2%N; reTok] else [].
Definition d1Of : Z := Z.of_N (lgSB l) - lgB l - Z.of_N (nth 1 (lTkB l) 0%N).
Definition d2Of : Z := Z.of_N (nth 1 (lTkA l) 0%N) - Z.of_N (nth 3 (lTkB l) 0%N).
Definition nP : nat := 4 * lp l + 10.
Definition nC : cst := cstF nP.
Definition ngA : Z := cUA nC + 4 * (lgA l - cUA (lc l)) + 260.
Definition ngB : Z := 4 * lgB l - 1120.
Definition nNA : Z := WB nP - 2.
Definition nTkA : list N := [2%N; ptp par] ++ reToks ++ deb (lp l) (lc l) (lgA l) (lgB l) kOf ++ lTkA l.
Definition ngSB : N := Z.to_N (WA nP - cCA nC - 3 * zA nP nC ngA ngB 0).
Definition nTkB : list N :=
  [2%N; Z.to_N (Z.of_N ngSB - ngB - (4 * d1Of + 82)); 2%N; Z.to_N (Z.of_N (ptp par) - (4 * d2Of - 69))] ++ skipn 2 nTkA.
Definition nextLv : Lv := mkLv nP nC ngA ngB nNA nTkA nTkB ngSB (Z.to_N nNA) (pnB par) (pnA par).
Lemma next_gSA : Z.of_N (lgSA nextLv) = lNA nextLv.
Proof.
  cbn [nextLv lgSA lNA]. unfold nNA, WB.
  assert (2 ^ 1 <= 2 ^ Z.of_nat (2 * nP + 3)) by (apply Z.pow_le_mono_r; lia). lia.
Qed.
End Map.
From L3 Require Import lin3e3_memo.
Definition SideL (l : Lv) : Prop :=
  lvNum l /\ (1 <= Z.of_N (lgSB l))%Z /\ (lgB l <= Z.of_N (lgSB l))%Z /\ Z.of_N (lgSA l) = lNA l /\
  lin3s2_train.memOK (lp l) (DgF (lp l)) = true /\ lin3s2_train.memOK (S (lp l)) (DgF (S (lp l))) = true.
Lemma lb0_of c c' : c -[tm]->* c' -> LB c c' 0.
Proof. intro R. apply multistep_evstep_iff in R. destruct R as [t R]. exists t. split; [apply Nat.le_0_l|exact R]. Qed.
Theorem memoSt_tab l : lvSt l -> SideL l -> Forall MemoOK (lvTab l).
Proof.
  destruct l as [p c gA0 gB0 NA TkA TkB gSB gSA nB nA].
  unfold lvSt, SideL, lvNum, lvTab. cbn [lp lc lgA lgB lNA lTkA lTkB lgSB lgSA].
  intros (HKA & HKB & MA & MB & MB0) ((Hp & HgA & HgB & HC & EgS & HNA) & Hg1 & HBle & ESA & HMp & HMP).
  assert (H1 : (1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0)%Z) by lia.
  pose proof (mA0_eq p c gA0 gB0 Hp HgA HgB HC H1) as EM.
  constructor; [|constructor; [|constructor]].
  -
    intro X. unfold certB. cbn [eq_ eL es eW eg eq' eL' es' eW' eg' ek].
    apply lb0_of. rewrite startW_den, den_S0. rewrite (member_end p TkB _ HMp), den_S0.
    pose proof (MB0 (N.to_nat gSB) (le_n _) (N.to_nat gSB) (den X 0inf) (ex_intro _ X eq_refl) (le_n _)) as R.
    replace (N.to_nat gSB - (S (mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) - Z.to_nat gB0))%nat
      with (N.to_nat (Z.to_N gB0)) in R by lia.
    exact R.
  -
    intro X. unfold certA. cbn [eq_ eL es eW eg eq' eL' es' eW' eg' ek].
    apply lb0_of. rewrite startW_den, den_S0. rewrite <- app_assoc. rewrite (member_end (S p) TkA _ HMP).
    cbn [app]. rewrite den_S0.
    pose proof (MA (N.to_nat gSA) (den X 0inf) (ex_intro _ X eq_refl) ltac:(lia)) as R.
    replace (N.to_nat (Z.to_N gA0)) with (Z.to_nat gA0) by lia.
    exact R.
Qed.
Lemma lvChk_side nz tbl l : lvChk nz tbl l = true ->
  lvNum l /\ (1 <= Z.of_N (lgSB l))%Z /\ (lgB l <= Z.of_N (lgSB l))%Z /\
  lin3s2_train.memOK (lp l) (DgF (lp l)) = true /\ lin3s2_train.memOK (S (lp l)) (DgF (S (lp l))) = true.
Proof.
  intro H. pose proof (memoChk_num tbl _ _ _ _ _ _ _ _ _ _ _ nz H) as HN.
  unfold lvChk, memoChkT, numB, runB, runA in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  end.
  repeat split; try assumption; try exact (proj1 HN); try apply HN; lia.
Qed.
Theorem step_any nz l l' : lvSt l -> SideL l -> lvChk nz (lvTab l) l' = true -> Z.of_N (lgSA l') = lNA l' ->
  lvSt l' /\ SideL l'.
Proof.
  intros HS HL H HE. pose proof (memoSt_tab l HS HL) as Ht.
  split; [exact (proj1 (lvChk_ok nz (lvTab l) l' Ht H))|].
  destruct (lvChk_side nz (lvTab l) l' H) as (A & B0 & B & C1 & D). unfold SideL. repeat split; try assumption; apply A.
Qed.
Theorem step nz par l : lvSt l -> SideL l -> lvChk nz (lvTab l) (nextLv par l) = true ->
  lvSt (nextLv par l) /\ SideL (nextLv par l).
Proof. intros HS HL H. exact (step_any nz l (nextLv par l) HS HL H (next_gSA par l)). Qed.
Theorem base nz l : lvChk nz [] l = true -> Z.of_N (lgSA l) = lNA l -> lvSt l /\ SideL l.
Proof.
  intros H HE. split; [exact (proj1 (lvChk_ok nz [] l (Forall_nil _) H))|].
  destruct (lvChk_side nz [] l H) as (A & B0 & B & C1 & D). unfold SideL. repeat split; try assumption; apply A.
Qed.
