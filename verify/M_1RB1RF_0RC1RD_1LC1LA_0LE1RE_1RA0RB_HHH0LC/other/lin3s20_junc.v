From BusyCoq Require BB62.
From L3 Require lin3r3_junc lin3r3_macro lin3s16_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_rfdesc lin3s14_rsim lin3s19_end lin3s20_front lin3t_round lin3k_phi.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint allb1 (n : nat) (l : list nat) : bool :=
  match n, l with
  | S n', x :: l' => if (x <=? 1)%nat then allb1 n' l' else false
  | _, _ => true
  end.
Lemma allb1_eq n : forall l, allb1 n l = forallb (fun x => (x <=? 1)%nat) (firstn n l).
Proof.
  induction n as [|n IH]; intro l; [reflexivity|]. destruct l as [|x l]; [reflexivity|].
  cbn [allb1 firstn forallb]. rewrite IH. destruct (x <=? 1)%nat; reflexivity.
Qed.
Fixpoint jtry2 (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym) (Te : tailT)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := (length Ds - L)%nat in
    if allb1 a Ds then
      match lin3r3_junc.jres (skipn a Ds) T W Te with
      | Some x => Some (firstn a Ds, skipn a Ds, x)
      | None => if (L <? length Ds)%nat then jtry2 c Ds (L + 2) T W Te else None
      end
    else if (L <? length Ds)%nat then jtry2 c Ds (L + 2) T W Te else None
  end.
Lemma jtry2_eq cnt : forall Ds L T W Te, jtry2 cnt Ds L T W Te = lin3r3_macro.jtry cnt Ds L T W Te.
Proof.
  induction cnt as [|c IH]; intros Ds L T W Te; [reflexivity|].
  cbn [jtry2 lin3r3_macro.jtry]. cbv zeta. rewrite IH, allb1_eq.
  destruct (forallb _ _); [|reflexivity].
  destruct (lin3r3_junc.jres _ _ _ _); reflexivity.
Qed.
Definition try_junc_v2 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r3_macro.findW (lin3r3_macro.jtab (vT v)) (vR v) with
    | Some (W, Te, R'') =>
      match jtry2 lin3r3_macro.JTRIES Ds 7 (vT v) (lin3r3_macro.rcells W) Te with
      | Some (U, _, (K, Ld', T', z, k)) =>
        match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
        | Some R3 => Some (lm_out (vL0 v) (vn v + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_junc_v2_eq v c : try_junc_v2 v c = try_junc_v v c.
Proof.
  unfold try_junc_v2, try_junc_v. destruct (vDg v) as [|[|[|[|d]]] Ds]; try reflexivity.
  destruct (lin3r3_macro.findW _ _) as [[[W Te] R'']|]; try reflexivity. rewrite jtry2_eq. reflexivity.
Qed.
Definition smallRuns (Z : list titem) : bool :=
  (match skipn 64 Z with [] => true | _ => false end) &&
  forallb (fun t => match t with TRun _ => true | TReg _ _ => false end) Z.
Definition juncS : smac := fun sc =>
  let '(c, Z) := sc in
  if smallRuns Z then
    let c2 := appR c (matI Z) in
    match mklmv c2 with
    | Some v => if bigDg v then
                  match try_junc_v2 v c2 with Some (c', k) => Some ((c', []), k) | None => None end
                else None
    | None => None
    end
  else None.
Theorem juncS_sound : SMSound juncS.
Proof.
  intros [c Z] [c' Z'] k. cbn [juncS]. destruct (smallRuns Z); [|discriminate]. cbv zeta.
  destruct (mklmv (appR c (matI Z))) as [v|] eqn:E; [|discriminate].
  destruct (bigDg v); [|discriminate].
  destruct (try_junc_v2 v (appR c (matI Z))) as [[c1 k1]|] eqn:EJ; [|discriminate].
  intro H. injection H as <- <- <-.
  rewrite try_junc_v2_eq, (try_junc_v_eq _ _ E) in EJ.
  unfold sden. cbn [matI]. rewrite appR_nil. exact (lin3r3_macro.try_junc_sound _ _ _ EJ).
Qed.
Definition moveL23 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match retN x with
  | Some r => Some (628%nat, r)
  | None =>
  match peelV x with
  | Some r => Some (340%nat, r)
  | None =>
  match peelSw x with
  | Some r => Some (340%nat, r)
  | None =>
  if noLM x then
    match firstLz msN x with
    | Some r => Some r
    | None =>
      match lin3s16_abs.peelL x with
      | Some r => Some (340%nat, r)
      | None => if bigEx x then None else tail20 lim x
      end
    end
  else
    match liftS juncS x with
    | Some r => Some (425%nat, r)
    | None =>
    match (if bigFE x then firstLz msBig x else None) with
    | Some r => Some r
    | None =>
      match front21 lim x with
      | Some r => Some r
      | None => tail20 lim x
      end
    end end
  end end end.
Theorem moveL23_sound lim x j y k : moveL23 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold moveL23. destruct (retN x) as [[y0 k0]|] eqn:ER.
  { intro H. injection H as _ <- <-. exact (retN_sound _ _ _ ER). }
  destruct (peelV x) as [[y0 k0]|] eqn:EP.
  { intro H. injection H as _ <- <-. exact (peelV_sound _ _ _ EP). }
  destruct (peelSw x) as [[y0 k0]|] eqn:EPS.
  { intro H. injection H as _ <- <-. exact (peelSw_sound _ _ _ EPS). }
  destruct (noLM x).
  - destruct (firstLz msN x) as [[j1 [y1 k1]]|] eqn:E.
    + intro H. injection H as <- <- <-. exact (firstLz_sound _ msN_sound _ _ _ _ E).
    + destruct (lin3s16_abs.peelL x) as [[y1 k1]|] eqn:EL.
      * intro H. injection H as _ <- <-. exact (lin3s16_abs.peelL_sound _ _ _ EL).
      * destruct (bigEx x); [discriminate|apply tail20_sound].
  - destruct (liftS juncS x) as [[y1 k1]|] eqn:EJ.
    { intro H. injection H as _ <- <-. exact (liftS_sound _ juncS_sound _ _ _ EJ). }
    destruct (if bigFE x then firstLz msBig x else None) as [[j1 [y1 k1]]|] eqn:EB.
    { destruct (bigFE x); [|discriminate]. intro H. injection H as <- <- <-.
      exact (firstLz_sound _ msBig_sound _ _ _ _ EB). }
    destruct (front21 lim x) as [[j1 [y1 k1]]|] eqn:E.
    + intro H. injection H as <- <- <-. exact (front21_sound _ _ _ _ _ E).
    + apply tail20_sound.
Qed.
