From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_late lin3d28_climb lin3d32_rho.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma c1_formula P : 1 <= P -> c1 P = (2 * Z.of_nat P + Z.of_nat (SW P) + 4)%Z.
Proof. intro HP. unfold c1. rewrite (U_P1 P HP), (U_P P HP). unfold e. lia. Qed.
Lemma c1_ge P : 1 <= P -> (2 * Z.of_nat P + 4 <= c1 P)%Z.
Proof. intro HP. rewrite (c1_formula P HP). lia. Qed.
Lemma c1_mod4 P : (c1 P mod 4 = 0)%Z.
Proof.
  pose proof (Lp_ge P). destruct (Ul_phiO_mod4 P t1 (S P) (or_intror eq_refl) ltac:(lia)) as [k Hk].
  unfold c1. rewrite Hk. rewrite Z.mul_comm, Z_mod_mult. reflexivity.
Qed.
Theorem beta_c1 P : 1 <= P -> beta (FO P t1) = (c1 (S P) - 4 * c1 P + 4)%Z.
Proof.
  intro HP. rewrite (beta_FO P t1 (or_intror eq_refl)), (c1_formula P HP), (c1_formula (S P) ltac:(lia)).
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
Theorem cstep_f P (e : Z) H : 1 <= P -> (cstep P e H + c1 (S P) = 4 * (e + c1 P) + Z.of_nat H - 4)%Z.
Proof. intro HP. unfold cstep. rewrite (beta_c1 P HP). lia. Qed.
Fixpoint hc (q : nat) : list nat := match q with O => [6 * Lp 0] | S q' => 6 * Lp (S q') :: hc q' end.
Lemma hc_len q : length (hc q) = S q.
Proof. induction q; cbn [hc length]; lia. Qed.
Lemma six_Lp j : (Z.of_nat (6 * Lp j) = 2 * 4 ^ Z.of_nat (S j) - 2)%Z.
Proof. pose proof (Lp_Z j). lia. Qed.
Lemma clast_cons P (e : Z) H Hs : clast P e (H :: Hs) = clast (S P) (cstep P e H) Hs.
Proof. reflexivity. Qed.
Theorem clast_mod4 q : forall P (e : Z), 1 <= P -> (clast P e (hc q) mod 4 = 2)%Z.
Proof.
  induction q as [|q IH]; intros P e HP.
  - cbn [hc]. rewrite clast_cons. cbn [clast]. pose proof (cstep_f P e (6 * Lp 0) HP) as E.
    change (Lp 0) with 1 in *. pose proof (c1_mod4 (S P)) as M. pose proof (c1_mod4 P) as M0.
    apply Z.mod_divide in M; [|lia]. destruct M as [m Hm].
    apply Z.mod_divide in M0; [|lia]. destruct M0 as [m0 Hm0].
    symmetry. apply Z.mod_unique with (q := (e + 4 * m0 - m)%Z); [left; lia|]. change (Z.of_nat (6 * 1)) with 6%Z in E. lia.
  - change (hc (S q)) with (6 * Lp (S q) :: hc q). rewrite clast_cons. apply IH. lia.
Qed.
Fixpoint digsZ (n : nat) (V : Z) (acc : list nat) : option (list nat) :=
  match n with
  | O => if (V =? 0)%Z then Some acc else None
  | S n' => digsZ n' (Z.shiftr V 2) (Z.to_nat (Z.land V 3) :: acc)
  end.
Definition letter (d : nat) : ps := match d with 0 => pD | 1 => pC | 2 => pB | _ => pA end.
Definition cand (P : nat) (f : Z) : list (nat * list ps) :=
  let V := ((f mod 4 - f) / 4)%Z in
  (match digsZ (S P) V [] with Some (d :: ds) => if d <=? 1 then [(1 - d, map letter ds)] else [] | _ => [] end) ++
  (match digsZ (S P) (V + 1) [] with
   | Some (d :: ds) => if d <=? 1 then [(1 - d, removelast (map letter ds) ++ [pDp])] else []
   | _ => [] end).
Fixpoint firstOK (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      if contactChk P f h w then
        match outW h w (gapOf P f h w) with Some o => Some o | None => firstOK P f cs' end
      else firstOK P f cs'
  end.
Lemma firstOK_sound P f cs o : firstOK P f cs = Some o ->
  exists h w, contactChk P f h w = true /\ outW h w (gapOf P f h w) = Some o.
Proof.
  induction cs as [|[h w] cs IH]; cbn [firstOK]; [discriminate|].
  destruct (contactChk P f h w) eqn:Ec; [|exact IH].
  destruct (outW h w (gapOf P f h w)) eqn:Eo; [|exact IH].
  intro E. inversion E; subst. exists h, w. auto.
Qed.
Fixpoint climbChk (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOK P f (cand P f) with
        | None => None
        | Some o' => climbChk (S P) (4 * f + H - 4) Hz' o'
        end
      else None
  end.
Theorem climbChk_sound Hs : forall P (e : Z) o Pt ft ot, 1 <= P ->
  climbChk P (e + c1 P) (map Z.of_nat Hs) o = Some (Pt, ft, ot) ->
  ClimbOK P e Hs /\ Pt = length Hs + P /\ ft = (clast P e Hs + c1 Pt)%Z.
Proof.
  induction Hs as [|H Hs IH]; intros P e o Pt ft ot HP HC.
  - cbn in HC. inversion HC; subst. cbn. split; [exact I|]. split; reflexivity.
  - cbn [map climbChk] in HC.
    destruct (andb (andb (Z.leb (e + c1 P) 2) (Z.even (e + c1 P))) (Z.leb 4 (Z.of_nat H))) eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [E2 Ev].
    apply Z.leb_le in E2. apply Z.leb_le in E4.
    destruct (firstOK P (e + c1 P) (cand P (e + c1 P))) as [o'|] eqn:Ef; [|discriminate].
    destruct (firstOK_sound _ _ _ _ Ef) as (h & w & Hc & Ho).
    pose proof (canonC_chk P e h w (fst o') (snd o') Hc ltac:(rewrite Ho; destruct o'; reflexivity)) as HCC.
    replace (4 * (e + c1 P) + Z.of_nat H - 4)%Z with (cstep P e H + c1 (S P))%Z in HC
      by (rewrite (cstep_f P e H HP); reflexivity).
    destruct (IH (S P) (cstep P e H) o' Pt ft ot ltac:(lia) HC) as (HOK & HPt & Hft).
    pose proof (c1_ge P HP). pose proof (c1_mod4 P) as M.
    split; [|split; [cbn [length]; lia | rewrite clast_cons; exact Hft]].
    cbn [ClimbOK]. split; [lia|]. split.
    + apply Z.mod_divide in M; [|lia]. destruct M as [m Hm].
      apply Z.even_spec in Ev. destruct Ev as [k Hk]. apply Z.even_spec. exists (k - 2 * m)%Z. lia.
    + split; [exact HCC|]. split; [lia | exact HOK].
Qed.
Fixpoint hcZ (q : nat) : list Z := match q with O => [6%Z] | S q' => (2 * 4 ^ Z.of_nat (S (S q')) - 2)%Z :: hcZ q' end.
Lemma hcZ_eq q : map Z.of_nat (hc q) = hcZ q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  change (hc (S q)) with (6 * Lp (S q) :: hc q). cbn [map hcZ]. rewrite IH, six_Lp. reflexivity.
Qed.
Corollary climbChk_hc q P (e : Z) o Pt ft ot : 1 <= P ->
  climbChk P (e + c1 P) (hcZ q) o = Some (Pt, ft, ot) -> andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) = true ->
  ClimbOK P e (hc q) /\ (clast P e (hc q) < 0)%Z /\ (clast P e (hc q) mod 4 = 2)%Z /\
  Pt = S q + P /\ ft = (clast P e (hc q) + c1 Pt)%Z.
Proof.
  intros HP HC Hf. rewrite <- hcZ_eq in HC.
  destruct (climbChk_sound (hc q) P e o Pt ft ot HP HC) as (HOK & HPt & Hft). rewrite hc_len in HPt.
  apply andb_prop in Hf as [Hf _]. apply Z.leb_le in Hf. pose proof (c1_ge Pt ltac:(lia)).
  split; [exact HOK|]. split; [lia|]. split; [exact (clast_mod4 q P e HP)|]. split; assumption.
Qed.
