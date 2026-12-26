From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition K0 : nat := 15.
Section X.
Variable cap : N.
Definition dsplit (t : N) : N * N :=
  match t with
  | N0 => (0, 0)
  | Npos p => match p with
    | xH => (1, 0) | xO xH => (2, 0) | xI xH => (3, 0)
    | xO (xO q) => (0, Npos q) | xI (xO q) => (1, Npos q) | xO (xI q) => (2, Npos q) | xI (xI q) => (3, Npos q)
    end
  end.
Lemma dsplit_ok t : let '(d, t') := dsplit t in t = 4 * t' + d /\ d < 4.
Proof. destruct t as [|p]; [cbn; lia|]. destruct p as [[q|q|]|[q|q|]|]; cbn [dsplit]; lia. Qed.
Fixpoint mk (n : nat) (t w low : N) (acc : list (N * N)) : list (N * N) :=
  match n with
  | O => acc
  | S n' => let '(d, t') := dsplit t in mk n' t' (N.min cap (4 * w)) (N.min cap (low + d * w)) ((d, low) :: acc)
  end.
Fixpoint val (l : list (N * N)) : N := match l with [] => 0 | (d, _) :: l' => d * 4 ^ N.of_nat (length l') + val l' end.
Fixpoint okl (l : list (N * N)) : Prop := match l with [] => True | (d, r) :: l' => d < 4 /\ r = N.min cap (val l') /\ okl l' end.
Lemma mk_ok n : forall t w low acc, okl acc -> low = N.min cap (val acc) -> w = N.min cap (4 ^ N.of_nat (length acc)) ->
  okl (mk n t w low acc) /\ length (mk n t w low acc) = (n + length acc)%nat /\
  exists u, val (mk n t w low acc) + 4 ^ N.of_nat (n + length acc) * u = val acc + 4 ^ N.of_nat (length acc) * t.
Proof.
  induction n as [|n IH]; intros t w low acc Ho Hl Hw; cbn [mk].
  - split; [exact Ho|]. split; [reflexivity|]. exists t. reflexivity.
  - pose proof (dsplit_ok t) as Hd. destruct (dsplit t) as [d t']. destruct Hd as [Ht Hd].
    assert (E4 : 4 ^ N.of_nat (length ((d, low) :: acc)) = 4 * 4 ^ N.of_nat (length acc))
      by (cbn [length]; rewrite Nat2N.inj_succ, N.pow_succ_r'; reflexivity).
    destruct (IH t' (N.min cap (4 * w)) (N.min cap (low + d * w)) ((d, low) :: acc)) as (I1 & I2 & u & I3).
    + cbn [okl]. auto.
    + cbn [val]. subst low w. set (A := 4 ^ _) in *. set (V := val acc) in *. clearbody A V.
      assert (C : d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia. destruct C as [-> |[-> |[-> | ->]]]; lia.
    + rewrite E4. subst w. lia.
    + split; [exact I1|]. split; [rewrite I2; cbn [length]; lia|]. exists u.
      rewrite E4 in I3. replace (S n + length acc)%nat with (n + length ((d, low) :: acc))%nat by (cbn [length]; lia).
      rewrite I3. cbn [val]. subst t. ring.
Qed.
Lemma val_lt l : okl l -> val l < 4 ^ N.of_nat (length l).
Proof.
  induction l as [|[d r] l IH]; intro H; [cbn; lia|]. destruct H as (Hd & _ & Hl). specialize (IH Hl). cbn [val length].
  rewrite Nat2N.inj_succ, N.pow_succ_r'. nia.
Qed.
Fixpoint lv (a : N) (l : list (N * N)) : N := match l with [] => a | (d, _) :: l' => lv (4 * a + d) l' end.
Lemma lv_ok l : forall a, lv a l = a * 4 ^ N.of_nat (length l) + val l.
Proof.
  induction l as [|[d r] l IH]; intro a; cbn [lv val length]; [rewrite N.mul_1_r; lia|].
  rewrite IH, Nat2N.inj_succ, N.pow_succ_r'. ring.
Qed.
Fixpoint xhigh (k : nat) (s : N) : list ps :=
  match k with O => blkN K0 ((4 ^ N.of_nat (S K0) - s - 1) / 3) | S k' => pA :: xhigh k' (s + 3) end.
Fixpoint xwalk (k : nat) (l : list (N * N)) (o : N) : list ps :=
  match k with
  | O => blkN K0 ((lv 0 l - o - 1) / 3)
  | S k' =>
    match l with
    | [] => []
    | (d, r) :: l' =>
      if r <? o then
        if d =? 1 then pD :: xhigh k' (o - r + 3)
        else if d =? 2 then pC :: xhigh k' (o - r + 2)
        else pB :: xhigh k' (o - r + 4)
      else
        let e := r - o in
        if d =? 0 then if e =? 1 then pDp :: xhigh k' 3 else pD :: xwalk k' l' (o + 3)
        else if d =? 1 then if e =? 0 then pD :: xhigh k' 3 else pC :: xwalk k' l' (o + 2)
        else if d =? 2 then if e =? 2 then pBp :: xhigh k' 3 else pB :: xwalk k' l' (o + 4)
        else if e =? 1 then pB :: xhigh k' 3 else pA :: xwalk k' l' (o + 3)
    end
  end.
Lemma pow_L n : 4 ^ N.of_nat (S n) = 3 * LpN n + 1.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite Nat2N.inj_succ, N.pow_succ_r', IH. cbn [LpN]. lia. Qed.
Lemma L_mono k : LpN K0 <= LpN (k + K0).
Proof. induction k as [|k IH]; [apply N.le_refl|]. cbn [Nat.add LpN]. lia. Qed.
Lemma LK0 : LpN K0 = 1431655765. Proof. reflexivity. Qed.
Ltac letter :=
  cbn [blkN]; cbv zeta;
  repeat match goal with
  | |- context [if ?a =? ?b then _ else _] => destruct (N.eqb_spec a b); [try (exfalso; lia)|try (exfalso; lia)]
  | |- context [if ?a <=? ?b then _ else _] => destruct (N.leb_spec a b); [try (exfalso; lia)|try (exfalso; lia)]
  end.
Lemma xhigh_ok k : forall s rho, 3 * rho + 1 + s = 4 ^ N.of_nat (S (k + K0)) -> s + 3 * N.of_nat k + 8 <= 2 ^ 30 -> xhigh k s = blkN (k + K0) rho.
Proof.
  induction k as [|k IH]; intros s rho Hr Hs; cbn [xhigh Nat.add].
  - cbn [Nat.add] in Hr. f_equal. rewrite <- Hr. replace (3 * rho + 1 + s - s - 1) with (rho * 3) by lia. apply N.div_mul. lia.
  - cbn [Nat.add] in Hr. rewrite Nat2N.inj_succ, N.pow_succ_r', pow_L in Hr. pose proof (L_mono k) as HL. rewrite LK0 in HL.
    change (2 ^ 30) with 1073741824 in *.
    rewrite (IH (s + 3) (rho - 3 * LpN (k + K0) - 2)); [|rewrite pow_L; lia|lia]. letter. reflexivity.
Qed.
Lemma xwalk_ok k : forall l o rho, okl l -> length l = S (k + K0) -> val l = 3 * rho + 1 + o -> rho < LpN (k + K0) ->
  o + 4 * N.of_nat k + 8 <= cap -> o + 4 * N.of_nat k + 16 <= 2 ^ 30 -> xwalk k l o = blkN (k + K0) rho.
Proof.
  induction k as [|k IH]; intros l o rho Ho Hn Hv Hr Hc Hs; cbn [xwalk Nat.add].
  - rewrite lv_ok, Hv. f_equal. replace (0 * _ + (3 * rho + 1 + o) - o - 1) with (rho * 3) by lia. apply N.div_mul. lia.
  - destruct l as [|[d r] l]; [discriminate|]. cbn [length] in Hn. injection Hn as Hn. destruct Ho as (Hd & Er & Ho).
    pose proof (val_lt l Ho) as HV. cbn [val] in Hv. rewrite Hn, pow_L in Hv, HV. cbn [Nat.add LpN] in Hr.
    pose proof (L_mono k) as HL. rewrite LK0 in HL. change (2 ^ 30) with 1073741824 in *.
    assert (HH : forall s rho', 3 * rho' + 1 + s = 3 * LpN (k + K0) + 1 -> s + 3 * N.of_nat k + 8 <= 1073741824 -> xhigh k s = blkN (k + K0) rho')
      by (intros s rho' H1 H2; apply xhigh_ok; [rewrite pow_L; exact H1|exact H2]).
    assert (HI : forall o' rho', val l = 3 * rho' + 1 + o' -> rho' < LpN (k + K0) -> o' <= o + 4 -> xwalk k l o' = blkN (k + K0) rho')
      by (intros o' rho' H1 H2 H3; apply IH; [exact Ho|exact Hn|exact H1|exact H2|lia|change (2 ^ 30) with 1073741824; lia]).
    clear IH Ho Hn. set (L := LpN (k + K0)) in *. set (V := val l) in *. set (B := blkN (k + K0)) in *.
    assert (Hlt : (r <? o) = (V <? o)) by (destruct (N.ltb_spec r o), (N.ltb_spec V o); try reflexivity; lia).
    rewrite Hlt. destruct (N.ltb_spec V o) as [Hb|Hb].
    + assert (r = V) by lia. subst r. clear Hlt.
      assert (C : d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia. destruct C as [-> |[-> |[-> | ->]]].
      * lia.
      * cbn [N.eqb Pos.eqb]. rewrite (HH _ (rho - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
      * cbn [N.eqb Pos.eqb]. rewrite (HH _ (rho - L - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
      * cbn [N.eqb Pos.eqb]. rewrite (HH _ (rho - 2 * L - 2)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
    + clear Hlt. assert (He : forall c, c < 8 -> (r - o =? c) = (V - o =? c)) by (intros c Hc8; destruct (N.eqb_spec (r - o) c), (N.eqb_spec (V - o) c); try reflexivity; lia).
      cbv zeta. rewrite !He by lia. clear He Er.
      assert (C : d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia. destruct C as [-> |[-> |[-> | ->]]]; cbn [N.eqb Pos.eqb].
      * destruct (N.eqb_spec (V - o) 1).
        -- rewrite (HH 3 (L - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
        -- rewrite (HI (o + 3) (rho - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
      * destruct (N.eqb_spec (V - o) 0).
        -- rewrite (HH 3 (rho - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
        -- rewrite (HI (o + 2) (rho - L - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
      * destruct (N.eqb_spec (V - o) 2).
        -- rewrite (HH 3 (L - 1)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
        -- rewrite (HI (o + 4) (rho - 2 * L - 2)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
      * destruct (N.eqb_spec (V - o) 1).
        -- rewrite (HH 3 (rho - 2 * L - 2)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
        -- rewrite (HI (o + 3) (rho - 3 * L - 2)) by lia. cbn [blkN]. fold L B. letter; reflexivity.
Qed.
End X.
Definition blkX (P : nat) (rho : N) : list ps :=
  if Nat.ltb K0 P then
    if rho <? lin3e0_fastphi.LpF P then
      let c := 4 * N.of_nat P + 64 in
      if c <=? 1073741824 then xwalk (P - K0) (mk c (S P) (3 * rho + 1) 1 0 []) 0
      else lin3e1b_fastphi2.blkW2 P rho
    else lin3e1b_fastphi2.blkW2 P rho
  else blkN P rho.
Lemma blkX_N P rho : blkX P rho = blkN P rho.
Proof.
  assert (W : lin3e1b_fastphi2.blkW2 P rho = blkN P rho) by (rewrite lin3e1b_fastphi2.blkW2_eq; apply lin3e0_fastphi.blkW_eq).
  unfold blkX. destruct (Nat.ltb_spec K0 P) as [HP|]; [|reflexivity]. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.ltb_spec rho (LpN P)) as [Hr|]; [|exact W]. cbv zeta. destruct (N.leb_spec (4 * N.of_nat P + 64) 1073741824) as [Hc|]; [|exact W].
  set (c := 4 * N.of_nat P + 64) in *. assert (Hc1 : 1 <= c) by lia.
  destruct (mk_ok c (S P) (3 * rho + 1) 1 0 []) as (H1 & H2 & u & H3); [exact I|cbn; lia|cbn [length]; change (4 ^ N.of_nat 0) with 1; lia|].
  cbn [length val] in H2, H3. rewrite Nat.add_0_r in H2, H3. change (4 ^ N.of_nat 0) with 1 in H3. rewrite pow_L in H3.
  assert (Hu : u = 0) by nia. subst u.
  assert (EP : P = (P - K0 + K0)%nat) by lia.
  rewrite (xwalk_ok c (P - K0) _ 0 rho); [f_equal; lia|exact H1|rewrite H2; lia|lia|rewrite <- EP; exact Hr|lia|change (2 ^ 30) with 1073741824; lia].
Qed.
Theorem blkX_eq P rho : blkX P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. rewrite blkX_N, lin3e1b_fastphi2.blkW2_eq. symmetry. apply lin3e0_fastphi.blkW_eq. Qed.
