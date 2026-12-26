From L3 Require lin3e17_any.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3r13_psi lin3e15_psi lin3e15_cross lin3e17_abs.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regE (w : list ps) : list rt := enc ((2 :: []) ++ dg w ++ [0])%nat.
Lemma regE_phi P w : okG w -> length w = P ->
  enc (fst (phiFN (FE P t1) (idx w))) = regE w /\ snd (phiFN (FE P t1) (idx w)) = t1.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  split; [|reflexivity]. cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
Lemma psiE_G P w : okG w -> length w = P -> psi (FE P t1) (idx w) = (Ev w - Z.of_N (baseF (FE P t1)) + 2 * Z.of_nat P)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE P t1) (idx w) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF, offF, hdF, rrF in E. cbn [isOdd] in E. rewrite Hb in E. specialize (E ltac:(lia) Hlt). rewrite E. lia.
Qed.
Definition okI (w : list ps) : bool := match okGS w with Some (l, sl) => sl + 2 <=? l | None => false end.
Lemma okI_ok w : okI w = true -> okG w /\ 1 <= idx w.
Proof.
  unfold okI. destruct (okGS w) as [[l sl]|] eqn:E; [|discriminate]. intro H. apply N.leb_le in H.
  destruct (okGS_ok w l sl E) as (A & _ & _ & B). split; [exact A|lia].
Qed.
Definition candX (P : nat) (T : Z) : option (list ps) :=
  let W := lowU P (Z.to_N T / 4) [] in
  if (tchk P T && okI W)%bool then Some W else
  let W4 := lowU P (Z.to_N (T + 4) / 4) [] in
  let X := removelast W4 ++ [pDp] in
  if (Nat.leb 1 P && tchk P (T + 4) && isDb (lastP W4) && okI X)%bool then Some X else None.
Fixpoint normG (fuel : nat) (Z : list ps) (j k : N) : option (list ps * N * N) :=
  if okI Z then Some (Z, j, k) else
  match fuel with
  | O => None
  | S f => match rnd Z with (Z', false, e) => normG f Z' (j + 1) (if e then k + 1 else k) | _ => None end
  end.
Lemma normG_val fuel : forall Z j k Zf j' k', normG fuel Z j k = Some (Zf, j', k') ->
  okG Zf /\ 1 <= idx Zf /\ length Zf = length Z /\ Ev Zf = (Ev Z - 4 * Z.of_N (k' - k))%Z /\ k <= k' /\ j <= j'.
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; destruct (okI_ok _ K); repeat split; try assumption; try lia;
         replace (k - k) with 0 by lia; lia); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (lin3e17_any.rnd_law _ _ _ _ E) as (L & EE & _). rewrite <- !lin3e17_any.Ew_Ev in EE. cbn [lin3e17_any.b2z] in EE.
  destruct (IH _ _ _ _ _ _ H) as (A & B & C & D & F & G).
  split; [exact A|]. split; [exact B|]. split; [lia|]. destruct e; cbn [lin3e17_any.b2z] in EE; (split; [lia|split; lia]).
Qed.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
Fixpoint sumN (hs : list N) : N := match hs with [] => 0 | h :: hs' => h + sumN hs' end.
