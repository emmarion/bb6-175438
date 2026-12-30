(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim d27_to_s14_ffast e1b_to_e1b_sim8 e4_to_s17_fast r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s14_lmove.
Import lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3e1b_sim9 lin3s3_ret lin3s11_tape lin3s11_frame lin3s14_ltape lin3r4_loc.
Definition lsmac := lscfg -> option (lscfg * N).
Definition LSound (f : lsmac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sdenL c) (sdenL c') k.
Definition liftV (e : tapeEdge) (g : lmv -> option (rcfg * N)) : lsmac := fun x =>
  let '((c,Z),ZL) := x in
  match e, Z with
  | BlankEnd, _ :: _ => None
  | _, _ =>
    match mklmv c with
    | Some v => match g v with Some (d,k) => Some (((d,Z),ZL),k) | None => None end
    | None => None
    end
  end.
Lemma liftV_sound e g : VSound e g -> LSound (liftV e g).
Proof.
  intros M [[c Z] ZL] y k. unfold liftV.
  destruct (mklmv c) as [v|] eqn:E; [|destruct e, Z; discriminate].
  destruct (g v) as [[d j]|] eqn:J; [|destruct e, Z; discriminate].
  pose proof (M _ _ _ J (den (matL ZL) 0inf) (den (matI Z) 0inf)) as Run.
  destruct e, Z; try discriminate; intro H; injection H as <- <-;
    cbn [sdenL sden]; rewrite !display_app, (mklmv_den _ _ _ _ E); exact Run.
Qed.
Definition m9L := liftV BlankEnd (at_lm9_v BlankEnd).
(* With fewer than two runs visible past the register, leave the
   transition to the next alternative in the script. *)
Definition longView v := if len2 (vR v) then at_lm9_v OpenEnd v else None.
Definition m9LR := liftV OpenEnd longView.
Theorem m9L_sound : LSound m9L.
Proof. apply liftV_sound, at_lm9_v_sound. Qed.
Theorem m9LR_sound : LSound m9LR.
Proof.
  apply liftV_sound. intros v d k. unfold longView.
  destruct (len2 _); [apply at_lm9_v_sound|discriminate].
Qed.
Lemma matI_TRun W Z : matI (map TRun W ++ Z) = W ++ matI Z.
Proof. induction W as [|r W IH]; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Lemma walkS_gen Tk1 Lr1 LL a Rr Z ZL : LL = stackN Tk1 ++ Lr1 -> Forall (le 2) (map N.to_nat Tk1) ->
  (2 <= a)%N ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL (((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL)) 0.
Proof.
  intros -> HF Ha. rewrite !sdenL_eq, stackN_den. apply walk_tokens; assumption.
Qed.
Lemma right_node_eq Tk1 b m Tk2 V z :
  den (pushm S0 2 (retV Tk2 [])) (den (regRuns (b + m - 1) m) (den (retV Tk1 V) z)) =
  den (pushm S0 2 (retV (Tk1 ++ toksN b m ++ Tk2) V)) z.
Proof.
  rewrite !pushm_den, <- retV_toks, !retV_app, !retV_image. reflexivity.
Qed.
Lemma walkS_node Tk1 b m Tk2 Lr2 ZL2 LL ZL1 a Rr Z : (2 <= a)%N ->
  LL = stackN Tk1 ++ [] -> Forall (le 2) (map N.to_nat Tk1) ->
  matL ZL1 = stackN Tk2 ++ Lr2 ++ matL ZL2 -> Forall (le 2) (map N.to_nat Tk2) ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), LTok b m :: ZL1))
     (sdenL (((C, Lr2, S1, pushm S0 2 (retV Tk2 [])), TReg (b + m - 1) m :: map TRun (retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), ZL2)) 0.
Proof.
  intros Ha -> HF1 EM HF2.
  rewrite !sdenL_eq, app_nil_r. cbn [matL matI]. rewrite EM, matI_TRun.
  rewrite !den_app, right_node_eq, <- !den_app.
  rewrite !app_assoc, <- !stackN_app, <- app_assoc, stackN_den, !den_app.
  apply walk_tokens; [|exact Ha].
  rewrite !map_app, !Forall_app. repeat split; [exact HF1|apply toksN_ge2|exact HF2].
Qed.
Lemma LB_refl x : LB x x 0.
Proof. exists O. split; [lia|apply multistep_0]. Qed.
Lemma LB_same x y : y = x -> LB x y 0.
Proof. intros ->. apply LB_refl. Qed.
End lin3s14_lmove.

Module lin3s14_rfdesc.
Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape
 lin3s14_lmove lin3r4_loc.
Lemma appL_appR c X Y : appL (appR c Y) X = appR (appL c X) Y.
Proof. destruct c as [[[q LL] s] RR]. reflexivity. Qed.
Definition framedMove : lsmac := fun x =>
  let '((c,Z),ZL) := x in
  match localMove false (match Z with [] => true | _ => false end) c with
  | Some (d,k) => Some (((d,Z),ZL),k)
  | None => None
  end.
Lemma framedMove_sound : LSound framedMove.
Proof.
  intros [[c Z] ZL] [[d Y] YL] k. unfold framedMove.
  set (b:=match Z with [] => true | _ => false end).
  destruct (localMove false b c) as [[d' k']|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-.
  assert (R:b=true -> den (matI Z) 0inf=0inf) by (unfold b; destruct Z; [reflexivity|discriminate]).
  pose proof (localMove_sound false b (den (matL ZL) 0inf) _ _ _ _ ltac:(discriminate) R E) as M.
  destruct c as [[[q LL] s] RR], d' as [[[q' LL'] s'] RR'].
  cbn [sdenL sden appL appR denote]. rewrite !den_app. exact M.
Qed.
End lin3s14_rfdesc.

Module lin3zh_engine.
(* Writing out the tape preserves the configuration. *)
Import lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3s14_lmove.
Definition norm (x:lscfg) : rcfg := let '(((q,LL,s,RR),Z),ZL) := x in (q,LL++matL ZL,s,RR++matI Z).
Lemma norm_den x : denote (norm x) = sdenL x.
Proof. destruct x as [[[[[q LL] s] RR] Z] ZL]. rewrite sdenL_eq. unfold norm. rewrite denote_eq, !den_app. reflexivity. Qed.
Definition ev (x y:lscfg) := sdenL x -[tm]->* sdenL y.
Lemma step_ok f x y k : LSound f -> f x = Some (y,k) -> ev x y.
Proof. intros F E. exact (lin3e11_left.LB_ev _ _ _ (F _ _ _ E)). Qed.
End lin3zh_engine.
