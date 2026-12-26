From L3 Require lin3e0_fastphi lin3s11_sim lin3s12_sim lin3s3_vdesc.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_sim lin3s15_child lin3s16_sim.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Lemma vKN_toks k : forall p, lin3s3_vdesc.vKN p k = toksN (S p) k.
Proof.
  induction k as [|k IH]; intro p; [reflexivity|].
  cbn [lin3s3_vdesc.vKN toksN]. rewrite IH, tok_eq, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
Definition vdMin : nat := 20000.
Definition vdescSP (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), []) =>
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                 [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v)]), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem vdescSP_sound vmin x y k : vdescSP vmin x = Some (y, k) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold vdescSP. destruct x as [[c Z] ZL]. destruct Z; [|discriminate]. destruct ZL; [|discriminate].
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct (vR v) eqn:ER; [|discriminate].
  destruct (vdec v) as [[[P T'|P T'|P|P1] s0]|] eqn:ED; try discriminate.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Eb; [|discriminate] end.
  intro H. injection H as <- <-.
  assert (ET : try_vdesc_v v c = Some (lm_out (stackN (lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v)
                             2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], (s0 + 1)%N)).
  { unfold try_vdesc_v. rewrite ER, ED.
    apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [Eb E2].
    apply andb_prop in Eb as [_ E1]. rewrite E1, E2, E3, E4. reflexivity. }
  rewrite (try_vdesc_v_eq c v Ev) in ET.
  pose proof (lin3s3_vdesc.try_vdesc_sound _ _ _ ET) as Run.
  rewrite sdenL_nil, sden_nil.
  assert (E : sdenL (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                      [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v)])) =
              denote (lm_out (stackN (lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v)
                             2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [])).
  { cbn [sdenL matL]. rewrite app_nil_r, <- lm_out_appL, sden_nil. cbn [app].
    rewrite vKN_toks, stackN_app, <- app_assoc. reflexivity. }
  refine (eq_rect _ (fun z => LB (denote c) z _) Run _ (eq_sym E)).
Qed.
Definition vdescS : lscfg -> option (lscfg * N) := vdescSP vdMin.
Theorem vdescS_sound x y k : vdescS x = Some (y, k) -> LB (sdenL x) (sdenL y) k.
Proof. apply vdescSP_sound. Qed.
Definition pre19 (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if (match Z with [] => true | _ => lin3s11_sim.smallZ Z end) then None else
    match mklmvS c with
    | Some v => if (lin3s11_sim.bigFD v || lin3s12_sim.bigCH v)%bool then None else firstLS lin3s16_sim.msR17 x
    | None => None
    end
  | _ => None
  end.
Lemma pre19_sound x j y k : pre19 x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [[c Z] ZL]. unfold pre19. destruct ZL; [|discriminate].
  destruct (match Z with [] => true | _ => lin3s11_sim.smallZ Z end); [discriminate|].
  destruct (mklmvS c) as [v|]; [|discriminate]. destruct (lin3s11_sim.bigFD v || lin3s12_sim.bigCH v)%bool; [discriminate|].
  apply (firstLS_sound _ lin3s16_sim.msR17_sound).
Qed.
