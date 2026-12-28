(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim d27_to_s14_ffast e1b_to_e1b_sim8 e4_to_s17_fast r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s14_lmove.
Import lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s2_level0 lin3s3_ret lin3s11_tape lin3s11_frame lin3s14_ltape lin3r4_loc.
Definition lsmac := lscfg -> option (lscfg * N).
Definition LSound (f : lsmac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sdenL c) (sdenL c') k.
Definition setL0 (v : lmv) (L : list run) : lmv :=
  LMV (vn v) L (vDg v) (vT v) (vR v) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Lemma left_split_app LL n L0 X : left_split LL = Some (n, L0) -> (2 <= length LL)%nat ->
  left_split (LL ++ X) = Some (n, L0 ++ X).
Proof.
  destruct LL as [|[[] a] rest]; cbn [left_split length]; try discriminate; intros H Hl.
  cbn [app left_split]. destruct (N.eqb_spec a 2) as [->|Ha].
  - destruct rest as [|[[] k] rest]; cbn [length] in Hl; [lia| |]; cbn [app]; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a); [|discriminate]. injection H as <- <-. reflexivity.
Qed.
Lemma len2_spec L : len2 L = true -> (2 <= length L)%nat.
Proof. destruct L as [|? [|? ?]]; cbn; try discriminate; lia. Qed.
Theorem mklmv_appL q LL s RR v X : mklmv (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmv (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmv] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Definition appLk (X : list run) (r : rcfg * N) : rcfg * N := (appL (fst r) X, snd r).
Ltac dmatch := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Lemma jump9_appL v X : try_jump9_v (setL0 v (vL0 v ++ X)) = option_map (appLk X) (try_jump9_v v).
Proof. unfold try_jump9_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. cbv zeta. dmatch; reflexivity. Qed.
Lemma round_appL n L0 X Y T R : try_round n (L0 ++ Y) X T R = option_map (appLk Y) (try_round n L0 X T R).
Proof. unfold try_round. dmatch; reflexivity. Qed.
Lemma sweep_appL n L0 X Y T R :
  lin3e1b_sim8.try_sweep n (L0 ++ Y) X T R = option_map (appLk Y) (lin3e1b_sim8.try_sweep n L0 X T R).
Proof.
  unfold lin3e1b_sim8.try_sweep. dmatch; try reflexivity.
  cbn [option_map appLk fst snd]. unfold lin3e1b_sim8.sweep_out, appLk, appL. cbv zeta. cbn [fst snd]. rewrite <- app_assoc. reflexivity.
Qed.
Theorem at_lm9_appL v c c2 X : at_lm9_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (at_lm9_v v c).
Proof.
  unfold at_lm9_v. rewrite jump9_appL. destruct (try_jump9_v v); [reflexivity|]. cbn [option_map].
  unfold setL0 at 1 2 3 4 5 6 7 8 9 10. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite round_appL. destruct (try_round _ _ _ _ _); [reflexivity|]. cbn [option_map].
  unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. apply sweep_appL.
Qed.
Definition m9L (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match at_lm9_v v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Theorem m9L_sound : LSound m9L.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9L].
  destruct c as [[[q LL] s] RR]. destruct (len2 LL) eqn:HL; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Hv; [|discriminate].
  destruct (at_lm9_v v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ea; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Hv HL) as Hv2.
  pose proof (at_lm9_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E.
  rewrite Ea in E. cbn [option_map appLk fst snd] in E.
  rewrite (at_lm9_v_eq _ _ Hv2) in E. exact (lin3e1b_sim9.at_lm9_sound _ _ _ E).
Qed.
Lemma matI_TRun W Z : matI (map TRun W ++ Z) = W ++ matI Z.
Proof. induction W as [|r W IH]; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Lemma Forall_app' (P : nat -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros H1 H2. apply Forall_app. split; assumption. Qed.
Lemma LB_eq a a' b b' k : a = a' -> b = b' -> LB a' b' k -> LB a b k.
Proof. intros -> ->. exact (fun h => h). Qed.
Lemma retV_pushm_app Tk1 a Rr Z :
  den (retV Tk1 (pushm S0 (a - 2) Rr)) (den (matI Z) 0inf) = den (retV Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))) 0inf.
Proof. rewrite (retV_den_gen Tk1 (pushm S0 (a - 2) Rr)), (retV_den_gen Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))), !pushm_den, den_app. reflexivity. Qed.
Lemma walkS_gen Tk1 Lr1 LL a Rr Z ZL : LL = stackN Tk1 ++ Lr1 -> Forall (le 2) (map N.to_nat Tk1) -> Tk1 <> [] ->
  (2 <= a)%N ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL (((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL)) 0.
Proof.
  intros EL1 HF1 HT Ha.
  eapply LB_eq; [| |apply (walk_gen Tk1 (Lr1 ++ matL ZL) a (Rr ++ matI Z) HT HF1 Ha)].
  - rewrite sdenL_eq, denote_eq, EL1, !den_app. cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq, !den_app, !pushm_den, retV_pushm_app. reflexivity.
Qed.
Lemma right_node_eq Tk1 b m Tk2 V z :
  den (pushm S0 2 (retV Tk2 [])) (den (regRuns (b + m - 1) m) (den (retV Tk1 V) z)) =
  den (pushm S0 2 (retV (Tk1 ++ toksN b m ++ Tk2) V)) z.
Proof.
  rewrite !pushm_den. f_equal. rewrite !retV_app.
  rewrite (retV_den_gen Tk2 (retV (toksN b m) (retV Tk1 V))). f_equal.
  rewrite (retV_den_gen (toksN b m)), retV_toks. reflexivity.
Qed.
Lemma walkS_node Tk1 b m Tk2 Lr2 ZL2 LL ZL1 a Rr Z : (1 <= m)%nat -> (2 <= a)%N ->
  LL = stackN Tk1 ++ [] -> Forall (le 2) (map N.to_nat Tk1) ->
  matL ZL1 = stackN Tk2 ++ Lr2 ++ matL ZL2 -> Forall (le 2) (map N.to_nat Tk2) ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), LTok b m :: ZL1))
     (sdenL (((C, Lr2, S1, pushm S0 2 (retV Tk2 [])), TReg (b + m - 1) m :: map TRun (retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), ZL2)) 0.
Proof.
  intros Hm Ha EL1 HF1 EM HF2.
  set (Tk := Tk1 ++ toksN b m ++ Tk2).
  assert (HF : Forall (le 2) (map N.to_nat Tk)).
  { unfold Tk. rewrite !map_app. apply Forall_app'; [exact HF1|]. apply Forall_app'; [apply toksN_ge2|exact HF2]. }
  assert (HT : Tk <> []).
  { unfold Tk. destruct m as [|m]; [lia|]. cbn [toksN]. destruct Tk1; discriminate. }
  eapply LB_eq; [| |apply (walk_gen Tk (Lr2 ++ matL ZL2) a (Rr ++ matI Z) HT HF Ha)].
  - rewrite sdenL_eq, denote_eq, EL1. cbn [matL]. rewrite EM. unfold Tk. rewrite !stackN_app, app_nil_r, !den_app.
    cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq. cbn [matI]. rewrite matI_TRun, !den_app, retV_pushm_app, right_node_eq. reflexivity.
Qed.
Lemma LB_refl x : LB x x 0.
Proof. exists O. split; [lia|apply multistep_0]. Qed.
Lemma LB_same x y : y = x -> LB x y 0.
Proof. intros ->. apply LB_refl. Qed.
End lin3s14_lmove.

Module lin3s14_rfdesc.
Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape lin3s14_fdesc lin3s14_ffast
 lin3s14_lmove lin3r4_loc.
Definition len3 (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ => true | _ => false end.
Lemma len3_tail v : len3 v = true -> exists r1 Rt, vR v = r1 :: Rt /\ Rt <> [].
Proof. unfold len3. destruct (vR v) as [|r1 [|r2 [|r3 Rt]]]; try discriminate. intros _. exists r1, (r2 :: r3 :: Rt). split; congruence. Qed.
Lemma fdesc_out12_vA_app v G Rt X c' k : Rt <> [] -> fdesc_out12_vA v G (Some Rt) = Some (c', k) ->
  fdesc_out12_vA (vapp v X) G (Some (Rt ++ X)) = Some (appR c' X, k).
Proof.
  intros HR H. unfold fdesc_out12_vA in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescA q q (vT v) s (vn v) G 0%N []) as [[[[q' s'] n'] A'] acc'].
  destruct (Nat.ltb q' q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdesc13_local : LocalV try_fdesc13_vA len3.
Proof.
  intros v c c2 c' k X Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdesc13_vA, try_fdescB_v, try_fdesc12_vA in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_out12_vA_app v G Rt X c' k HR H).
Qed.
Lemma fdesc_outF_app v G Rt X c1 ZL : Rt <> [] -> fdesc_outS v G (Some Rt) = Some (c1, ZL) ->
  fdesc_outS (vapp v X) G (Some (Rt ++ X)) = Some (appR c1 X, ZL).
Proof.
  intros HR H. unfold fdesc_outS in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescS q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'].
  destruct (Nat.leb (q' + 3) q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdescF_rlocal v c c2 c1 ZL X : len3 v = true -> try_fdescS v c = Some (c1, ZL) ->
  try_fdescS (vapp v X) c2 = Some (appR c1 X, ZL).
Proof.
  intros Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdescS in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_outF_app v G Rt X c1 ZL HR H).
Qed.
Lemma appR_nil c : appR c [] = c.
Proof. destruct c as [[[q LL] s] RR]. cbn [appR]. rewrite app_nil_r. reflexivity. Qed.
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
