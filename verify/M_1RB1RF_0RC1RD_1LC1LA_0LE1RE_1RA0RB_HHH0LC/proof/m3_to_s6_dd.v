(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r2_to_r6_sym
 lin3r4_loc r3_junc_to_junc r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r6_desc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_fdesc lin3c1_entry.
Definition gtok (p : nat) : nat := 6 * Lp p + 2.
End lin3r6_desc.

Module lin3s9_uo.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s9_fresh lin3b2_fast.
Local Open Scope N_scope.
Definition freshU (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + (j + cellsW (blkN p (lp - (1 + j)))) - (j + cellsW (blkN p (lp - (3 + j)))).
Lemma freshU_eq q p T : findp 64 1 q = Some p -> freshU q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q).
Proof.
  intro Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  rewrite <- Eq in EA, EB. rewrite EA, EB, !cellsW_top in EU.
  unfold freshU. cbv zeta. rewrite shiftl_LpN. unfold sF in *. pose proof (LpN_pos q).
  lia.
Qed.
Local Close Scope N_scope.
Definition UoQ (P : nat) : Z :=
  match findp 64 1 P with
  | Some p => Z.of_N (freshU P p)
  | None => lin3d25_window.UoN P
  end.
Theorem UoQ_eq P : UoQ P = lin3d25_window.UoN P.
Proof.
  unfold UoQ. destruct (findp 64 1 P) as [p|] eqn:Hp; [|reflexivity].
  unfold lin3d25_window.UoN. rewrite (freshU_eq P p t1 Hp).
  rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. unfold sF. reflexivity.
Qed.
End lin3s9_uo.

Module lin3r3_macro.
Import lin3s10_lm lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3r3_win lin3r3_junc.
Local Open Scope nat_scope.

(* After its first 2 the register is a binary word U followed by
   one of these suffixes. Every return sweeps over U unchanged. *)
Definition joinDigits T :=
  match T with
  | tE => [1;1;0;1;0;1;0;2;0]
  | t1 => [1;1;0;2;1;1;0]
  | _ => []
  end.
(* The three possible contacts prescribe how many returns to run.
   Eight blank cells per return give the right cut. The simulation
   computes every output cell and counts its own local steps. *)
Definition Epr : list run := [(S1,6%N);(S0,1%N);(S1,7%N)].
Definition Elr : list run := [(S1,12%N);(S0,1%N);(S1,2%N)].
Definition Evr : list run := [(S1,3%N);(S0,1%N);(S1,6%N)].
Definition WEr (E : list run) : list run := (S0,30%N) :: (S1,6%N) :: (S0,6%N) :: E.
Definition W1r (E : list run) : list run := (S0,2%N) :: E.
Definition jtab T :=
  match T with
  | tE => [(WEr Epr, 14); (WEr Elr, 15); (WEr Evr, 14)]
  | t1 => [(W1r Epr, 5); (W1r Elr, 3); (W1r Evr, 4)]
  | _ => []
  end.
Fixpoint findW (tab : list (list run * nat)) (RR : list run) :=
  match tab with
  | [] => None
  | (W, K) :: tab' => match strip W RR with Some R' => Some (W, K, R') | None => findW tab' RR end
  end.
Lemma findW_spec tab RR W K R' : findW tab RR = Some (W, K, R') -> RR = W ++ R'.
Proof.
  induction tab as [|[W0 K0] tab IH]; cbn [findW]; [discriminate|].
  destruct (strip W0 RR) eqn:Hs; [|exact IH].
  intro H. injection H as <- <- <-. apply strip_spec. exact Hs.
Qed.
Definition rcells (W : list run) := flat_map (fun '(b,k) => repeat b (N.to_nat k)) W.
Lemma den_rcells W r : den W r = rcells W *> r.
Proof.
  induction W as [|[b k] W IH]; [reflexivity|]. cbn [den rcells flat_map].
  rewrite IH. unfold rcells. rewrite Str_app_assoc, repeat_lpow_sym. reflexivity.
Qed.

Definition joinInput T W K :=
  flat (enc (joinDigits T)) ++ tc T ++ rcells W ++ [S0]^^(K * 8).
Definition joinWith (fuel : nat) (v : lmv) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    let T := vT v in
    let a := length Ds - length (joinDigits T) in
    let U := firstn a Ds in
    if list_nat_eqb (skipn a Ds) (joinDigits T) && forallb (fun d => d <=? 1) U then
      match findW (jtab T) (vR v) with
      | Some (W,K,R') =>
        match take_gap BlankEnd R' (N.of_nat (K * 8)) with
        | Some R2 =>
          match lwinK fuel K (joinInput T W K) with
          | Some (cs,k) =>
            let LL := (S0,2%N) :: (S1,(vn v + N.of_nat (3*K))%N) :: vL0 v in
            let RR := pushL (S0 :: flat (enc (2 :: U)) ++ cs) R2 in
            Some ((C,LL,S1,RR), k)
          | None => None end
        | None => None end
      | None => None end
    else None
  | _ => None
  end.
Lemma joinWith_sound fuel : VSound BlankEnd (joinWith fuel).
Proof.
  intros [n L0 Dg T R0] c' k. unfold joinWith, readV. lmred. intro H.
  destruct Dg as [|[|[|[|d]]] Ds]; try discriminate.
  set (a := length Ds - length (joinDigits T)) in *.
  set (U := firstn a Ds) in *.
  destruct (list_nat_eqb (skipn a Ds) (joinDigits T) && forallb (fun d => d <=? 1) U) eqn:E; [|discriminate].
  destruct (findW (jtab T) R0) as [[[W K] R']|] eqn:HW; [|discriminate].
  destruct (take_gap BlankEnd R' (N.of_nat (K * 8))) as [R2|] eqn:HR; [|discriminate].
  destruct (lwinK fuel K (joinInput T W K)) as [[cs k0]|] eqn:HJ; [|discriminate].
  apply Some_pair_inj in H as [<- <-]. intros l r. cbv beta iota zeta delta [edgeTail denoteAt].
  apply andb_prop in E as [ED EU]. apply list_nat_eqb_eq in ED.
  assert (HD : Ds = U ++ joinDigits T) by (rewrite <- ED; symmetry; apply firstn_skipn).
  assert (HU : Forall (fun d => d <= 1) U).
  { apply Forall_forall. intros d Hd. rewrite forallb_forall in EU. apply Nat.leb_le, EU, Hd. }
  pose proof (win_rounds fuel U K _ _ _ (den L0 l) (N.to_nat n) (den R2 0inf) HU HJ) as J.
  apply (take_gap_spec _ _ _ _ r) in HR. cbn [edgeTail] in HR.
  unfold joinInput in J. rewrite !cfgR_eq, !Str_app_assoc in J.
  rewrite HD, (findW_spec _ _ _ _ _ HW), den_app, (den_rcells W), HR, Nat2N.id.
  change (2 :: U ++ joinDigits T) with ((2 :: U) ++ joinDigits T).
  rewrite cfgR_eq, enc_app. unfold flat at 1. rewrite flat_map_app, Str_app_assoc.
  rewrite (proj1 (pushL_den _ _ 0inf (fun _ => eq_refl))).
  cbn [Str_app den]. rewrite Str_app_assoc.
  replace (N.to_nat (n + N.of_nat (3 * K))) with (3 * K + N.to_nat n) by lia.
  exact J.
Qed.
Definition try_junc_v := joinWith WFUEL.
Definition try_junc_sound := joinWith_sound WFUEL.
End lin3r3_macro.

Module lin3s6_dd.
Import lin3s10_lm.
Import lin3t_round lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3e0_sim7 lin3d28_dd.
Definition try_ddj_v (v : lmv) : option (rcfg * N) :=
  if tail_eqb (vT v) t1 then
  match vR v with
  | (S0, g) :: (S1, a) :: (S0, b) :: (S1, d) :: (S0, H) :: Rt =>
    if (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool then
      match lin3d28_dd.ddcontact (vX v) with
      | Some Y => Some (lm_out (vL0 v) (vn v + 3) Y tE (pushm S0 (H - 4) Rt), 0%N)
      | None => None
      end
    else None
  | _ => None
  end
  else None.
Theorem try_ddj_sound : VSound OpenEnd try_ddj_v.
Proof.
  intros [n L0 Dg T R'] c' k. unfold try_ddj_v, readV. lmred.
  destruct (tail_eqb T t1) eqn:ET; [|discriminate]. apply tail_eqb_eq in ET. subst T.
  destruct R' as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] H] Rt]]]]]; try discriminate.
  destruct (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool eqn:EC; [|discriminate].
  repeat match type of EC with (_ && _)%bool = true => apply andb_prop in EC as [EC ?] end.
  repeat match goal with Hb : N.eqb _ _ = true |- _ => apply N.eqb_eq in Hb; subst end.
  match goal with Hb : N.leb 4 H = true |- _ => apply N.leb_le in Hb; rename Hb into HH end.
  destruct (ddcontact (enc Dg)) as [Y|] eqn:ED; [|discriminate].
  intro Hs. apply Some_pair_inj in Hs. destruct Hs as [<- <-].
  intros l r. cbn [edgeTail]. rewrite lm_out_display, pushm_den. cbn [den].
  pose proof (dd_sound (enc Dg) Y (den L0 l) (N.to_nat n)
                ([S0]^^(N.to_nat (H - 4)) *> den Rt r) ED) as R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|].
  replace (N.to_nat H) with (4 + N.to_nat (H - 4)) by lia. rewrite <- app_lpow_add.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia.
  cbn [tc] in *. exact Ht.
Qed.
End lin3s6_dd.
