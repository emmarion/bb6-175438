From L3 Require Import c0_to_c0_closure.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump.
Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint lpos (p : nat) : positive := match p with O => xH | S p' => xI (xO (lpos p')) end.
Definition LpF (p : nat) : N := Npos (lpos p).
Lemma LpF_eq p : LpF p = LpN p.
Proof.
  induction p as [|p IH]; [reflexivity|]. unfold LpF in *. cbn [lpos LpN]. rewrite <- IH. lia.
Qed.
Lemma LpN_q p : 3 * LpN p + 1 = 4 ^ N.of_nat (S p).
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [LpN].
  rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Fixpoint val4 (ds : list N) : N := match ds with [] => 0 | d :: ds' => d + 4 * val4 ds' end.
Fixpoint dig4 (p : positive) : list N :=
  match p with
  | xH => [1] | xO xH => [2] | xI xH => [3]
  | xO (xO q) => 0 :: dig4 q | xI (xO q) => 1 :: dig4 q
  | xO (xI q) => 2 :: dig4 q | xI (xI q) => 3 :: dig4 q
  end.
Definition digN (n : N) : list N := match n with N0 => [] | Npos p => dig4 p end.
Lemma dig4_spec : forall p, val4 (dig4 p) = Npos p /\ Forall (fun d => d < 4) (dig4 p).
Proof.
  fix IH 1. intro p.
  destruct p as [[q|q|]|[q|q|]|]; cbn [dig4 val4];
    try (destruct (IH q) as [H1 H2]; split; [rewrite H1; lia|constructor; [lia|exact H2]]);
    (split; [reflexivity|repeat constructor]).
Qed.
Lemma digN_spec n : val4 (digN n) = n /\ Forall (fun d => d < 4) (digN n).
Proof. destruct n as [|p]; [split; [reflexivity|constructor]|apply dig4_spec]. Qed.
Lemma val4_zeros ds k : val4 (ds ++ repeat 0 k) = val4 ds.
Proof.
  induction ds as [|d ds IH]; cbn [app val4].
  - induction k as [|k IHk]; [reflexivity|]. cbn [repeat val4]. rewrite IHk. lia.
  - rewrite IH. reflexivity.
Qed.
Lemma nth_lt4 ds i : Forall (fun d => d < 4) ds -> nth i ds 0 < 4.
Proof. intro HF. revert i. induction HF as [|d ds Hd HF IH]; intros [|i]; cbn [nth]; auto; lia. Qed.
Definition lowv (ds : list N) (i : nat) : N := val4 (firstn i ds).
Lemma lowv_S ds : forall i, (i < length ds)%nat ->
  lowv ds (S i) = lowv ds i + 4 ^ N.of_nat i * nth i ds 0.
Proof.
  unfold lowv. induction ds as [|d ds IH]; intros i Hi; cbn [length] in Hi; [lia|].
  destruct i as [|i].
  - cbn [firstn val4 nth N.of_nat]. rewrite N.pow_0_r. lia.
  - change (val4 (firstn (S (S i)) (d :: ds))) with (d + 4 * val4 (firstn (S i) ds)).
    change (val4 (firstn (S i) (d :: ds))) with (d + 4 * val4 (firstn i ds)). cbn [nth].
    rewrite IH by lia. rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Lemma lowv_full ds : lowv ds (length ds) = val4 ds.
Proof. unfold lowv. rewrite firstn_all. reflexivity. Qed.
Lemma lowv_mono ds i j : (i <= j)%nat -> lowv ds i <= lowv ds j.
Proof.
  intro H. induction H as [|j H IH]; [lia|].
  destruct (Nat.lt_ge_cases j (length ds)) as [Hj|Hj].
  - rewrite lowv_S by exact Hj. lia.
  - unfold lowv in *. rewrite (firstn_all2 (n:=S j) ds) by lia. rewrite (firstn_all2 (n:=j) ds) in IH by lia. lia.
Qed.
Lemma lowv_lt ds i : Forall (fun d => d < 4) ds -> lowv ds i < 4 ^ N.of_nat i.
Proof.
  intro HF. induction i as [|i IH]; [unfold lowv; cbn; lia|].
  destruct (Nat.lt_ge_cases i (length ds)) as [Hi|Hi].
  - rewrite lowv_S by exact Hi. rewrite Nat2N.inj_succ, N.pow_succ_r'.
    assert (nth i ds 0 < 4) by (apply nth_lt4; exact HF).
    assert (lowv ds i + 4 ^ N.of_nat i * nth i ds 0 <= 4 ^ N.of_nat i * (1 + nth i ds 0)) by nia. nia.
  - unfold lowv in *. rewrite (firstn_all2 (n:=S i) ds) by lia. rewrite (firstn_all2 (n:=i) ds) in IH by lia.
    rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Definition K0 : nat := 10.
Definition CAP : N := 4 ^ 10.
Definition delta (t : N) : N := if t =? 0 then 3 else if t =? 1 then 2 else if t =? 2 then 4 else 3.
Definition phT (t : N) : ps := if t =? 0 then pD else if t =? 1 then pC else if t =? 2 then pB else pA.
Definition wstep1 (t : N) (low : option N) (m : bool) (dl : N) : option (ps * bool * N) :=
  if m then (if dl + 8 <=? CAP then Some (pA, true, dl + 3) else None)
  else match low with
  | None => if (dl + 8 <=? CAP) && (t <=? 3) then Some (phT t, false, dl + delta t) else None
  | Some v =>
    if dl <=? v then
      let r := v - dl in
      if t =? 0 then (if r =? 1 then Some (pDp, true, 2) else if 4 <=? r then Some (pD, false, dl + 3) else None)
      else if t =? 1 then (if r =? 0 then Some (pD, true, 2) else if 3 <=? r then Some (pC, false, dl + 2) else None)
      else if t =? 2 then (if r =? 2 then Some (pBp, true, 2) else if 5 <=? r then Some (pB, false, dl + 4) else None)
      else if t =? 3 then (if r =? 1 then Some (pB, true, 2) else if 4 <=? r then Some (pA, false, dl + 3) else None)
      else None
    else if (dl + 8 <=? CAP) && (1 <=? t) && (t <=? 3) then Some (phT (t - 1), true, dl - v - 1 + delta (t - 1))
    else None
  end.
Fixpoint walk (ms : list N) (p jmin : nat) (L0 : N) (m : bool) (dl : N) (n : nat) {struct n} : option (list ps * bool * N) :=
  match n with
  | O => Some ([], m, dl)
  | S n' =>
    match ms with
    | [] => None
    | t :: ms' =>
      match wstep1 t (if Nat.leb p jmin then Some L0 else None) m dl with
      | None => None
      | Some (x, m', dl') =>
        match walk ms' (p - 1) jmin L0 m' dl' n' with
        | None => None
        | Some (ws, m2, dl2) => Some (x :: ws, m2, dl2)
        end
      end
    end
  end.
Definition Vm (ds : list N) (m : bool) (p : nat) : N :=
  if m then 4 ^ N.of_nat (S p) - 1 else lowv ds (S p).
Lemma blkN_x p rho : let l := LpN p in
  blkN (S p) rho =
  (if rho =? 0 then pDp :: blkN p (l - 1)
   else if rho <=? l then pD :: blkN p (rho - 1)
   else if rho <=? 2 * l then pC :: blkN p (rho - l - 1)
   else if rho =? 2 * l + 1 then pBp :: blkN p (l - 1)
   else if rho <=? 3 * l + 1 then pB :: blkN p (rho - 2 * l - 2)
   else pA :: blkN p (rho - 3 * l - 2)).
Proof. reflexivity. Qed.
Ltac ncases t := repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try subst t; try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  | H : context [N.eqb ?a ?b] |- _ => destruct (N.eqb_spec a b); try subst t; try lia
  | H : context [N.leb ?a ?b] |- _ => destruct (N.leb_spec a b); try lia
  end.
Lemma wstep1_ok ds p t low m dl rho x m' dl' :
  Forall (fun d => d < 4) ds -> (S p < length ds)%nat -> (K0 < S p)%nat ->
  t = nth (S p) ds 0 ->
  (low = None -> CAP <= lowv ds (S p)) ->
  (forall v, low = Some v -> lowv ds (S p) = v) ->
  3 * rho + 1 + dl = Vm ds m (S p) ->
  wstep1 t low m dl = Some (x, m', dl') ->
  exists rho', blkN (S p) rho = x :: blkN p rho' /\ 3 * rho' + 1 + dl' = Vm ds m' p.
Proof.
  intros HF Hlen HK Ht HN HS Hinv Hw.
  pose proof (LpN_q p) as Hq. set (l := LpN p) in *. set (q := 4 ^ N.of_nat (S p)) in *.
  assert (HCq : CAP <= q).
  { unfold q, CAP. apply N.pow_le_mono_r; [lia|]. unfold K0 in HK. lia. }
  assert (Hq4 : 4 ^ N.of_nat (S (S p)) = 4 * q) by (unfold q; rewrite (Nat2N.inj_succ (S p)), N.pow_succ_r'; lia).
  assert (Ht4 : t < 4) by (subst t; apply nth_lt4; exact HF).
  assert (HV : lowv ds (S (S p)) = lowv ds (S p) + q * t) by (subst t q; apply lowv_S; lia).
  assert (Hlow : lowv ds (S p) < q) by (apply lowv_lt; exact HF).
  clear Ht. assert (HCAP : CAP = 1048576) by reflexivity.
  rewrite blkN_x. fold l. revert Hw.
  unfold wstep1, Vm in *. fold q.
  assert (Htc : t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct Htc as [-> | [-> | [-> | ->]]]; destruct m.
  all: try (rewrite Hq4 in Hinv; clear HF Hlen HK HN HS HV Hlow; ncases t; intro Hw; try discriminate Hw; injection Hw as <- <- <-;
             exists (rho - 3 * l - 2); split; [reflexivity|]; lia).
  all: destruct low as [v|];
    [specialize (HS v eq_refl); rewrite HV in Hinv; unfold delta, phT; destruct (N.leb_spec dl v) as [Hdv|Hdv]
    |specialize (HN eq_refl); rewrite HV in Hinv; unfold delta, phT].
  all: clear HF Hlen HK HV; ncases t; cbn [andb]; intro Hw; try discriminate Hw; injection Hw as <- <- <-.
  all: first [ exists (l - 1); split; [reflexivity|]; lia
             | exists (rho - 1); split; [reflexivity|]; lia
             | exists (rho - l - 1); split; [reflexivity|]; lia
             | exists (rho - 2 * l - 2); split; [reflexivity|]; lia
             | exists (rho - 3 * l - 2); split; [reflexivity|]; lia ].
Qed.
Lemma lowv_S' ds i : lowv ds (S i) = lowv ds i + 4 ^ N.of_nat i * nth i ds 0.
Proof.
  destruct (Nat.lt_ge_cases i (length ds)) as [Hi|Hi]; [apply lowv_S; exact Hi|].
  rewrite (nth_overflow ds 0 Hi). unfold lowv. rewrite (firstn_all2 (n:=S i) ds) by lia.
  rewrite (firstn_all2 (n:=i) ds) by lia. lia.
Qed.
Theorem walk_ok ds jmin L0 : Forall (fun d => d < 4) ds ->
  (forall p, (K0 < p)%nat -> (p <= jmin)%nat -> lowv ds p = L0 /\ L0 < CAP) ->
  (forall p, (K0 < p)%nat -> (jmin < p)%nat -> (p < length ds)%nat -> CAP <= lowv ds p) ->
  forall n p ms m dl rho ws m' dl',
  (p < length ds)%nat -> (K0 + n <= p)%nat ->
  (forall j, (j < n)%nat -> nth j ms 0 = nth (p - j) ds 0) ->
  3 * rho + 1 + dl = Vm ds m p ->
  walk ms p jmin L0 m dl n = Some (ws, m', dl') ->
  exists rho', blkN p rho = ws ++ blkN (p - n) rho' /\ 3 * rho' + 1 + dl' = Vm ds m' (p - n).
Proof.
  intros HF HJ1 HJ2. induction n as [|n IH]; intros p ms m dl rho ws m' dl' Hp Hn Hms Hinv Hw.
  - cbn [walk] in Hw. injection Hw as <- <- <-. exists rho. rewrite Nat.sub_0_r. split; [reflexivity|exact Hinv].
  - destruct p as [|p']; [lia|]. cbn [walk] in Hw. destruct ms as [|t ms']; [discriminate|].
    destruct (wstep1 t (if Nat.leb (S p') jmin then Some L0 else None) m dl) as [[[x m1] dl1]|] eqn:Ew;
      [|discriminate].
    destruct (walk ms' (S p' - 1) jmin L0 m1 dl1 n) as [[[ws1 m2] dl2]|] eqn:Ew2; [|discriminate].
    injection Hw as <- <- <-.
    assert (Ht : t = nth (S p') ds 0) by (specialize (Hms 0%nat ltac:(lia)); cbn [nth] in Hms; rewrite Hms; f_equal; lia).
    destruct (wstep1_ok ds p' t (if Nat.leb (S p') jmin then Some L0 else None) m dl rho x m1 dl1 HF Hp ltac:(lia) Ht) as (rho1 & H1 & H2).
    + destruct (Nat.leb_spec (S p') jmin); [discriminate|]. intros _. apply HJ2; lia.
    + destruct (Nat.leb_spec (S p') jmin); [|discriminate]. intros v Hv. injection Hv as <-.
      apply (HJ1 (S p')); lia.
    + exact Hinv.
    + exact Ew.
    + replace (S p' - 1)%nat with p' in Ew2 by lia.
      destruct (IH p' ms' m1 dl1 rho1 ws1 m2 dl2 ltac:(lia) ltac:(lia)
                  ltac:(intros j Hj; specialize (Hms (S j) ltac:(lia)); cbn [nth] in Hms; rewrite Hms; f_equal; lia)
                  H2 Ew2) as (rho' & H3 & H4).
      exists rho'. rewrite H1, H3. split; [reflexivity|]. replace (S p' - S n)%nat with (p' - n)%nat by lia. exact H4.
Qed.
Fixpoint fnz (ds : list N) (i : nat) : nat :=
  match ds with
  | [] => i
  | d :: ds' => if Nat.leb K0 i && negb (d =? 0) then i else fnz ds' (S i)
  end.
Lemma fnz_spec ds : forall i, (i <= fnz ds i)%nat /\
  (forall j, (i <= j)%nat -> (K0 <= j)%nat -> (j < fnz ds i)%nat -> nth (j - i) ds 0 = 0) /\
  ((fnz ds i - i < length ds)%nat -> (K0 <= fnz ds i)%nat /\ nth (fnz ds i - i) ds 0 <> 0).
Proof.
  induction ds as [|d ds IH]; intro i; cbn [fnz length].
  - split; [lia|]. split; [intros; lia|]. intro; lia.
  - destruct (Nat.leb_spec K0 i) as [HK|HK]; destruct (N.eqb_spec d 0) as [Hd|Hd]; cbn [andb negb].
    + destruct (IH (S i)) as (A1 & A2 & A3). split; [lia|]. split.
      * intros j Hj HKj Hjf. destruct (Nat.eq_dec j i) as [->|Hne]; [rewrite Nat.sub_diag; exact Hd|].
        replace (j - i)%nat with (S (j - S i)) by lia. cbn [nth]. apply A2; lia.
      * intro H. destruct A3 as [B1 B2]; [lia|]. split; [exact B1|].
        replace (fnz ds (S i) - i)%nat with (S (fnz ds (S i) - S i)) by lia. exact B2.
    + split; [lia|]. split; [intros; lia|]. intros _. rewrite Nat.sub_diag. split; [exact HK|exact Hd].
    + destruct (IH (S i)) as (A1 & A2 & A3). split; [lia|]. split.
      * intros j Hj HKj Hjf. destruct (Nat.eq_dec j i) as [->|Hne]; [lia|].
        replace (j - i)%nat with (S (j - S i)) by lia. cbn [nth]. apply A2; lia.
      * intro H. destruct A3 as [B1 B2]; [lia|]. split; [exact B1|].
        replace (fnz ds (S i) - i)%nat with (S (fnz ds (S i) - S i)) by lia. exact B2.
    + destruct (IH (S i)) as (A1 & A2 & A3). split; [lia|]. split.
      * intros j Hj HKj Hjf. destruct (Nat.eq_dec j i) as [->|Hne]; [lia|].
        replace (j - i)%nat with (S (j - S i)) by lia. cbn [nth]. apply A2; lia.
      * intro H. destruct A3 as [B1 B2]; [lia|]. split; [exact B1|].
        replace (fnz ds (S i) - i)%nat with (S (fnz ds (S i) - S i)) by lia. exact B2.
Qed.
Lemma pow_mono_K0 j : (K0 <= j)%nat -> CAP <= 4 ^ N.of_nat j.
Proof. intro H. unfold CAP. apply N.pow_le_mono_r; [lia|]. unfold K0 in H. lia. Qed.
Lemma jmin_facts ds : Forall (fun d => d < 4) ds ->
  let jmin := fnz ds 0 in
  (forall p, (K0 < p)%nat -> (p <= jmin)%nat -> lowv ds p = lowv ds K0 /\ lowv ds K0 < CAP) /\
  (forall p, (K0 < p)%nat -> (jmin < p)%nat -> (p < length ds)%nat -> CAP <= lowv ds p).
Proof.
  intros HF jmin. destruct (fnz_spec ds 0) as (_ & A2 & A3). fold jmin in A2, A3.
  rewrite Nat.sub_0_r in A3.
  assert (A2' : forall j, (K0 <= j)%nat -> (j < jmin)%nat -> nth j ds 0 = 0).
  { intros j H1 H2. specialize (A2 j ltac:(lia) H1 H2). rewrite Nat.sub_0_r in A2. exact A2. }
  assert (HK : lowv ds K0 < CAP) by (apply lowv_lt; exact HF).
  assert (Hc : forall d, (K0 + d <= jmin)%nat -> lowv ds (K0 + d) = lowv ds K0).
  { induction d as [|d IHd]; intro Hd; [rewrite Nat.add_0_r; reflexivity|].
    rewrite Nat.add_succ_r, lowv_S', A2' by lia. rewrite IHd by lia. lia. }
  split.
  - intros p Hp Hj. split; [|exact HK]. replace p with (K0 + (p - K0))%nat by lia. apply Hc. lia.
  - intros p Hp Hj Hl. destruct (A3 ltac:(lia)) as [B1 B2].
    pose proof (lowv_mono ds (S jmin) p ltac:(lia)) as H1. rewrite lowv_S' in H1.
    pose proof (pow_mono_K0 jmin B1). nia.
Qed.
Definition blkW (P : nat) (rho : N) : list ps :=
  if Nat.ltb K0 P then
    let ds0 := digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0 (S P - length ds0) in
      match walk (rev_append ds []) P (fnz ds 0) (lowv ds K0) false 0 (P - K0) with
      | Some (ws, m, dl) => ws ++ blkN K0 ((Vm ds m K0 - dl - 1) / 3)
      | None => blkN P rho
      end
    else blkN P rho
  else blkN P rho.
Theorem blkW_eq P rho : blkW P rho = blkN P rho.
Proof.
  unfold blkW. destruct (Nat.ltb_spec K0 P) as [HP|HP]; [|reflexivity].
  destruct (digN_spec (3 * rho + 1)) as [Hv HF0].
  set (ds0 := digN (3 * rho + 1)) in *.
  destruct (Nat.leb_spec (length ds0) (S P)) as [Hl|Hl]; [|reflexivity].
  set (ds := ds0 ++ repeat 0 (S P - length ds0)).
  assert (Hlen : length ds = S P) by (unfold ds; rewrite length_app, repeat_length; lia).
  assert (HF : Forall (fun d => d < 4) ds).
  { unfold ds. apply Forall_app. split; [exact HF0|]. apply Forall_forall. intros x Hx.
    apply repeat_spec in Hx. lia. }
  rewrite <- rev_alt.
  destruct (walk (rev ds) P (fnz ds 0) (lowv ds K0) false 0 (P - K0)) as [[[ws m] dl]|] eqn:Ew; [|reflexivity].
  destruct (jmin_facts ds HF) as [J1 J2].
  destruct (walk_ok ds (fnz ds 0) (lowv ds K0) HF J1 J2 (P - K0) P (rev ds) false 0 rho ws m dl
              ltac:(lia) ltac:(lia)) as (rho' & H1 & H2).
  - intros j Hj. rewrite rev_nth by lia. rewrite Hlen. f_equal; lia.
  - unfold Vm. rewrite <- Hlen, lowv_full. unfold ds. rewrite val4_zeros, Hv. lia.
  - exact Ew.
  - rewrite H1. assert (E : (P - (P - K0))%nat = K0) by lia. rewrite E in H2 |- *. f_equal. f_equal.
    replace (Vm ds m K0 - dl - 1) with (rho' * 3) by lia. rewrite N.div_mul by lia. reflexivity.
Qed.
Definition phiENW (P : nat) (rho : N) : list nat := (2 :: dg (blkW P rho) ++ [0])%nat.
Definition phiONW (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkW P (LpF P - 1)) ++ [0])%nat
  else if s <=? LpF P then (2 :: 1 :: dg (blkW P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkW P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENW (P : nat) (rho : N) : list nat * tailT := (vbody [] (blkW P rho), vtail (blkW P rho)).
Definition phiVO_hwNW (P : nat) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], blkW P (LpF P - 1))
  else if s <=? LpF P then ([1%nat], blkW P (s - 1)) else ([0%nat], blkW P (s - LpF P - 1)).
Definition phiVONW (P : nat) (s : N) : list nat * tailT :=
  (vbody (fst (phiVO_hwNW P s)) (snd (phiVO_hwNW P s)), vtail (snd (phiVO_hwNW P s))).
Definition phiFNW (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENW P s, T)
  | FO P T => (phiONW P s, T)
  | FVE P => phiVENW P s
  | FVO P => phiVONW P s
  end.
Definition maxSNW (F : fam) : N :=
  match F with FE P _ | FVE P => LpF P - 1 | FO P _ | FVO P => 2 * LpF P end.
Lemma blkW_fast P rho : blkW P rho = blkFast P rho.
Proof. rewrite blkW_eq, blkFast_eq. reflexivity. Qed.
Theorem phiFNW_eq F s : phiFNW F s = phiFN F s.
Proof.
  destruct F as [P T|P T|P|P]; cbn [phiFNW phiFN];
    unfold phiENW, phiEN, phiONW, phiON, phiVENW, phiVEN, phiVONW, phiVON, phiVO_hwNW, phiVO_hwN;
    rewrite ?LpF_eq, ?blkW_fast; reflexivity.
Qed.
Theorem maxSNW_eq F : maxSNW F = maxSN F.
Proof. destruct F; cbn [maxSNW maxSN]; rewrite LpF_eq; reflexivity. Qed.
