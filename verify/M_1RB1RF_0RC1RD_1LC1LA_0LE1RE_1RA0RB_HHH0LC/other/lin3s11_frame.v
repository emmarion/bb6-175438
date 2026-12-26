From BusyCoq Require BB62.
From L3 Require lin3d28_dd lin3s10_core lin3s4_guard lin3s4_iter lin3s6_dd lin3s6_guard.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3s10_lm lin3s11_tape.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition smac := scfg -> option (scfg * N).
Definition SMSound (f : smac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sden c) (sden c') k.
Lemma strip_app A : forall RR R' X, strip A RR = Some R' -> strip A (RR ++ X) = Some (R' ++ X).
Proof.
  induction A as [|[b n] A IH]; intros RR R' X H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct RR as [|[b' n'] RR]; [discriminate|]. cbn [app].
    destruct (sym_eqb b b' && N.eqb n n')%bool; [|discriminate]. apply IH, H.
Qed.
Lemma pushn_app b n R X : R <> [] -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof.
  intro HR. destruct n as [|p]; [reflexivity|]. destruct R as [|[b' k] R]; [congruence|].
  cbn [app pushn]. destruct (sym_eqb b b'); reflexivity.
Qed.
Lemma parse_go7_app n : forall RR acc Dg T R2 X, (length RR <= n)%nat -> parse_go7 RR acc = Some (Dg, T, R2) ->
  (2 <= length R2)%nat -> parse_go7 (RR ++ X) acc = Some (Dg, T, R2 ++ X).
Proof.
  induction n as [|n IH]; intros RR acc Dg T R2 X Hl H H2.
  - destruct RR; [|cbn in Hl; lia]. cbn in H. injection H as _ _ <-. cbn in H2. lia.
  - destruct RR as [|[[] a] R1].
    + cbn in H. injection H as _ _ <-. cbn in H2. lia.
    + destruct R1 as [|[[] j] R2'].
      * cbn in H. injection H as _ _ <-. cbn in H2. lia.
      * cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
      * cbn [app]. cbn [parse_go7] in H |- *.
        destruct (a <=? dmax)%N; [|injection H as <- <- <-; reflexivity].
        destruct (j / 3 =? 0)%N.
        -- destruct (j =? 2)%N; [|discriminate].
           destruct (a =? 1)%N; [injection H as <- <- <-; reflexivity|].
           destruct (a =? 2)%N; [injection H as <- <- <-; reflexivity|discriminate].
        -- destruct (j / 3 <=? qmax)%N; [|discriminate].
           destruct (j mod 3 =? 0)%N.
           ++ apply IH; [cbn in Hl; lia | exact H | exact H2].
           ++ destruct (j mod 3 =? 1)%N; injection H as <- <- <-; reflexivity.
    + cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
Qed.
Definition parse7R (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then parse_go7 ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma parse7_R RR : parse7 RR = match parse7R RR with Some (Dg, T, _) => Some (Dg, T) | None => None end.
Proof. destruct RR as [|[[] a] R1]; try reflexivity. cbn. destruct (1 <=? a)%N; reflexivity. Qed.
Lemma parse7R_app RR Dg T R2 X : parse7R RR = Some (Dg, T, R2) -> (2 <= length R2)%nat ->
  parse7R (RR ++ X) = Some (Dg, T, R2 ++ X).
Proof.
  destruct RR as [|[[] a] R1]; try discriminate. cbn [parse7R app].
  destruct (1 <=? a)%N; [|discriminate]. intros H H2.
  exact (parse_go7_app (length ((S0, (a - 1)%N) :: R1)) _ [] Dg T R2 X (le_n _) H H2 : parse_go7 ((S0, (a - 1)%N) :: R1 ++ X) [] = _).
Qed.
Definition mklmvS (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Definition vapp (v : lmv) (X : list run) : lmv :=
  LMV (vn v) (vL0 v) (vDg v) (vT v) (vR v ++ X) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Theorem mklmvS_spec c v : mklmvS c = Some v -> mklmv c = Some v /\ forall X, mklmv (appR c X) = Some (vapp v X).
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmvS]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|] eqn:E2; try discriminate.
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. split.
  - cbn [mklmv]. rewrite E1, parse7_R, E2, E3. reflexivity.
  - intro X. cbn [appR mklmv]. rewrite E1, parse7_R, (parse7R_app _ _ _ _ X E2) by (cbn; lia).
    rewrite (strip_app _ _ _ X E3). reflexivity.
Qed.
Lemma lm_out_app L0 n X T R2 Y : appR (lm_out L0 n X T R2) Y = lm_out L0 n X T (R2 ++ Y).
Proof. unfold lm_out. cbn [appR]. rewrite app_assoc. reflexivity. Qed.
Definition LocalV (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : Prop :=
  forall v c c2 c' k X, guard v = true -> g v c = Some (c', k) -> g (vapp v X) c2 = Some (appR c' X, k).
Definition liftV (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : smac :=
  fun sc => let '(c, Z) := sc in
    match mklmvS c with
    | Some v => if guard v then match g v c with Some (c', k) => Some ((c', Z), k) | None => None end else None
    | None => None
    end.
Theorem liftV_sound g guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> g v c = m c) ->
  LocalV g guard -> SMSound (liftV g guard).
Proof.
  intros Hm Heq Hl [c Z] [c' Z'] k. cbn [liftV].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (g v c) as [[c1 k1]|] eqn:Ev; [|discriminate].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (Hl v c (appR c (matI Z)) c1 k1 (matI Z) Eg Ev) as H1.
  rewrite (Heq _ _ (HX (matI Z))) in H1.
  exact (Hm _ _ _ H1).
Qed.
Definition ddjG (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ :: _ :: _ :: _ => true | _ => false end.
Theorem ddj_local : LocalV try_ddj_v ddjG.
Proof.
  intros v c c2 c' k X Hg H. unfold ddjG in Hg. unfold try_ddj_v in H |- *. cbn [vapp vT vR vX vL0 vn].
  destruct (tail_eqb (vT v) t1); [|discriminate].
  destruct (vR v) as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] Hh] [|r Rt]]]]]]; try discriminate.
  cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3d28_dd.ddcontact (vX v)) as [Y|]; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Definition try_ddj_s : smac := liftV try_ddj_v ddjG.
Theorem try_ddj_s_sound : SMSound try_ddj_s.
Proof. exact (liftV_sound _ _ _ lin3s6_dd.try_ddj_sound try_ddj_v_eq ddj_local). Qed.
Fixpoint rshortF (n : nat) (R : list run) : bool :=
  match n with
  | O => false
  | S n' => match R with
            | [] => false
            | (S0, g) :: R' => if (8 <? g)%N then true else rshortF n' R'
            | _ :: R' => rshortF n' R'
            end
  end.
Lemma rshortF_app n : forall R X, rshortF n R = true -> lin3s4_guard.rshort n (R ++ X) = true.
Proof.
  induction n as [|n IH]; intros R X H; [discriminate|].
  destruct R as [|[[] g] R]; cbn in H |- *; [discriminate| |apply IH, H].
  destruct (8 <? g)%N; [reflexivity|apply IH, H].
Qed.
Definition len2 (R : list run) : bool := match R with _ :: _ :: _ => true | _ => false end.
Definition iterG (v : lmv) : bool := (rshortF 64 (vR v) && len2 (vR v))%bool.
Lemma iterG_spec v : iterG v = true -> rshortF 64 (vR v) = true /\ len2 (vR v) = true.
Proof.
  unfold iterG. destruct (rshortF 64 (vR v)); [|discriminate]. destruct (len2 (vR v)); [|discriminate]. auto.
Qed.
Definition iterB (mi : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match lin3s10_core.itlC mi (vX v) (vT v) G 0 0 with
    | (Zz, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Zz T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Lemma iterB_local mi v c c2 c' k X : len2 (vR v) = true ->
  iterB mi v c = Some (c', k) -> iterB mi (vapp v X) c2 = Some (appR c' X, k).
Proof.
  intros Hg H. unfold len2 in Hg. unfold iterB in H |- *. cbn [vapp vR vX vT vL0 vn].
  destruct (vR v) as [|[[] G] [|r Rt]]; try discriminate.
  cbn [app]. destruct (lin3s10_core.itlC mi (vX v) (vT v) G 0 0) as [[[Zz T'] kk] u].
  destruct (Nat.leb 2 kk); [|discriminate].
  assert (E : c' = lm_out (vL0 v) (vn v + 3 * N.of_nat kk) Zz T' (pushn S0 (G - N.of_nat u) (r :: Rt)) /\ k = N.of_nat kk)
    by (injection H as E1 E2; split; symmetry; assumption).
  clear H. destruct E as [-> ->].
  rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Lemma ifSome {A : Type} (b : bool) (x : option A) y : (if b then x else None) = Some y -> x = Some y.
Proof. destruct b; [exact (fun h => h)|discriminate]. Qed.
Lemma iterV_eq v c : try_iterV_v v c = if lin3s4_guard.rshort 64 (vR v) then iterB lin3s4_iter.maxIter v c else None.
Proof. reflexivity. Qed.
Theorem iterV_local : LocalV try_iterV_v iterG.
Proof.
  intros v c c2 c' k X Hg H. destruct (iterG_spec v Hg) as [Hs Hl].
  rewrite iterV_eq in H |- *.
  pose proof (ifSome _ _ _ H) as H1. clear H.
  rewrite (rshortF_app _ _ X Hs : lin3s4_guard.rshort 64 (vR (vapp v X)) = true).
  exact (iterB_local _ v c c2 c' k X Hl H1).
Time Qed.
Definition try_iterV_s : smac := liftV try_iterV_v iterG.
Theorem try_iterV_s_sound : SMSound try_iterV_s.
Proof. exact (liftV_sound _ _ _ lin3s6_guard.try_iterV_sound try_iterV_v_eq iterV_local). Qed.
