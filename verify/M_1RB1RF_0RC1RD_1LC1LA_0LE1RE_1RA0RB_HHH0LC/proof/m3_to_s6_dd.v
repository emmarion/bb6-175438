(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r2_to_r6_sym
 r3_junc_to_junc r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r6_desc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_fdesc lin3c1_entry.
Definition gtok (p : nat) : nat := 6 * Lp p + 2.
Definition dtrain (q : nat) : list nat := flat_map (fun p => [2; gtok p]) (seq 2 (q - 2)).
Lemma tok_pow p : gtok p = 2 ^ (2 * p + 3).
Proof.
  unfold gtok. induction p as [|p IH]; [reflexivity|].
  cbn [Lp]. replace (2 * S p + 3) with (S (S (2 * p + 3))) by lia. rewrite !Nat.pow_succ_r'. lia.
Qed.
Lemma dtrain_S q : 2 <= q -> dtrain (S q) = dtrain q ++ [2; gtok q].
Proof.
  intro Hq. unfold dtrain. replace (S q - 2) with (S (q - 2)) by lia. rewrite seq_S, flat_map_app.
  cbn [flat_map app]. replace (2 + (q - 2)) with q by lia. reflexivity.
Qed.
Lemma ls_app_r l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fstep_free q T s n l0 : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2))) (tc T *> 0inf).
Proof.
  intros HT Hq Hs.
  pose proof (Lp_pos (q - 1)) as Hl.
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) T HT ltac:(lia)) as [c Hc].
  replace (2 * Lp (q - 1) - 1 - 1) with (2 * Lp (q - 1) - 2) in Hc by lia.
  set (b := usedF (FO q T) s s + usedEnd (FO q T) + c).
  destruct (fstep q T s n b l0 0inf _ _ c HT Hq Hs Hc (le_n b)) as (_ & _ & H).
  rewrite zeros_inf in H. fold b in H. rewrite Nat.sub_diag in H. cbn [lpow Str_app] in H.
  exact H.
Qed.
Theorem fdesc_free q : forall T s n l0, T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 (dtrain q ++ [2; 6 + 3 * s + n])) 2 (enc (phiO 1 (2 * Lp 1 - 2))) (tc T *> 0inf).
Proof.
  induction q as [|q IH]; intros T s n l0 HT Hq Hs; [lia|].
  destruct (Nat.eq_dec q 1) as [->|Hq1].
  - exact (fstep_free 2 T s n l0 HT Hq Hs).
  - assert (Hq2 : 2 <= q) by lia.
    eapply evstep_trans; [apply (fstep_free (S q) T s n l0 HT Hq Hs)|].
    replace (S q - 1) with q by lia.
    eapply evstep_trans; [apply (IH T (2 * Lp q - 2) 2 (ls l0 [2; 6 + 3 * s + n]) HT Hq2 ltac:(lia))|].
    replace (6 + 3 * (2 * Lp q - 2) + 2) with (gtok q) by (unfold gtok; pose proof (Lp_ge5 q ltac:(lia)); lia).
    rewrite dtrain_S by exact Hq2. rewrite !ls_app_r. apply evstep_refl.
Qed.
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
Definition freshW (P p : nat) : list nat :=
  (2 :: 0 :: dg (repeat pA (P - p) ++ blkN p (LpN p - (3 + N.of_nat (P - p))%N)) ++ [0])%nat.
Definition memOKQ (P : nat) (Dg : list nat) : bool :=
  match findp 64 1 P with
  | Some p => (Nat.leb 1 P && list_nat_eqb Dg (freshW P p))%bool
  | None => lin3s2_train.memOK P Dg
  end.
End lin3s9_uo.

Module lin3r3_macro.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3r3_junc.
Definition Epr : list run := [(S1,6%N);(S0,1%N);(S1,7%N)].
Definition Elr : list run := [(S1,12%N);(S0,1%N);(S1,2%N)].
Definition Evr : list run := [(S1,3%N);(S0,1%N);(S1,6%N)].
Definition WEr (E : list run) : list run := (S0,30%N) :: (S1,6%N) :: (S0,6%N) :: E.
Definition W1r (E : list run) : list run := (S0,2%N) :: E.
Definition rcells (W : list run) : list Sym := cellsR (map (fun '(b, k) => (b, N.to_nat k)) W).
Lemma repeat_lpowb (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Lemma den_rcells W r : den W r = rcells W *> r.
Proof.
  induction W as [|[b k] W IH]; [reflexivity|]. cbn [den rcells map cellsR flat_map].
  rewrite IH. unfold rcells, cellsR. rewrite Str_app_assoc, repeat_lpowb. reflexivity.
Qed.
Definition jtab (T : tailT) : list (list run * tailT) :=
  match T with
  | tE => [(WEr Epr, t1); (WEr Elr, t011); (WEr Evr, tE)]
  | t1 => [(W1r Epr, t0011); (W1r Elr, tE); (W1r Evr, t1)]
  | _ => []
  end.
Fixpoint findW (tab : list (list run * tailT)) (R' : list run) : option (list run * tailT * list run) :=
  match tab with
  | [] => None
  | (W, Te) :: tab' => match strip W R' with Some R'' => Some (W, Te, R'') | None => findW tab' R' end
  end.
Lemma findW_spec tab R' W Te R'' : findW tab R' = Some (W, Te, R'') -> R' = W ++ R''.
Proof.
  induction tab as [|[W0 T0] tab IH]; cbn [findW]; [discriminate|].
  destruct (strip W0 R') eqn:Hs.
  - intro H. injection H as <- <- <-. apply strip_spec. exact Hs.
  - exact IH.
Qed.
Fixpoint jtry (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym) (Te : tailT)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := length Ds - L in
    let U := firstn a Ds in
    let Ld := skipn a Ds in
    let next := if L <? length Ds then jtry c Ds (L + 2) T W Te else None in
    if forallb (fun x => x <=? 1) U then
      match jres Ld T W Te with Some x => Some (U, Ld, x) | None => next end
    else next
  end.
Lemma jtry_spec cnt : forall Ds L T W Te U Ld x, jtry cnt Ds L T W Te = Some (U, Ld, x) ->
  Ds = U ++ Ld /\ Forall (fun d => d <= 1) U /\ jres Ld T W Te = Some x.
Proof.
  induction cnt as [|c IH]; intros Ds L T W Te U Ld x H; cbn [jtry] in H; [discriminate|].
  destruct (forallb (fun x => x <=? 1) (firstn (length Ds - L) Ds)) eqn:Hf.
  - destruct (jres (skipn (length Ds - L) Ds) T W Te) eqn:Hj.
    + injection H as <- <- <-. split; [symmetry; apply firstn_skipn|]. split; [|exact Hj].
      apply Forall_forall. intros d Hd. rewrite forallb_forall in Hf. apply Nat.leb_le, Hf, Hd.
    + destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ _ H).
  - destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ _ H).
Qed.
Definition JTRIES : nat := 24.
Definition try_junc (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | None => None
    | Some (n, L0) =>
      match parse7 RR with
      | None => None
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | None => None
        | Some R' =>
          match Dg with
          | 2 :: Ds =>
            match findW (jtab T) R' with
            | None => None
            | Some (W, Te, R'') =>
              match jtry JTRIES Ds 7 T (rcells W) Te with
              | None => None
              | Some (U, Ld, (K, Ld', T', z, k)) =>
                match rest_take R'' (N.of_nat (K * ZR)) with
                | None => None
                | Some R3 => Some (lm_out L0 (n + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
                end
              end
            end
          | _ => None
          end
        end
      end
    end
  | _ => None
  end.
Theorem try_junc_sound : MSound try_junc.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  cbn [try_junc] in H.
  destruct (left_split LL) as [[n L0]|] eqn:HL; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:HS; [|discriminate].
  destruct Dg as [|[|[|[|d]]] Ds]; try discriminate.
  destruct (findW (jtab T) R') as [[[W Te] R'']|] eqn:HW; [|discriminate].
  destruct (jtry JTRIES Ds 7 T (rcells W) Te) as [[[U Ld] [[[[K Ld'] T'] z] k0]]|] eqn:HJ; [|discriminate].
  destruct (rest_take R'' (N.of_nat (K * ZR))) as [R3|] eqn:HR; [|discriminate].
  injection H as <- <-.
  apply jtry_spec in HJ as (-> & HU & Hj).
  pose proof (lm_in _ _ _ _ _ _ _ HL HS) as E0.
  match goal with |- LB (denote ?x) _ _ =>
    assert (E1 : denote x = cfgR (den L0 0inf) (N.to_nat n) (enc (2 :: U ++ Ld)) (tc T *> den R' 0inf)) by exact E0;
    rewrite E1 end.
  unfold LB. rewrite lm_out_den.
  rewrite (findW_spec _ _ _ _ _ HW), den_app, (den_rcells W), (rest_take_spec _ _ _ HR), pushn_den.
  rewrite !Nat2N.id.
  match goal with |- context [N.to_nat (n + N.of_nat ?x)] => replace (N.to_nat (n + N.of_nat x)) with (3 * K + N.to_nat n) by lia end.
  pose proof (jres_sound U Ld T (rcells W) Te K Ld' T' z k0 (den L0 0inf) (N.to_nat n) (den R3 0inf) HU Hj) as J.
  destruct J as [t [Ht Hm]]. exists t. split; [exact Ht|exact Hm].
Qed.
End lin3r3_macro.

Module lin3m3_chain.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e0_sim7.
Lemma ident_cfg l0 n X Y T T' (w : list Sym) r : flat Y ++ tc T' = tc T ++ w ->
  cfgR l0 n X (tc T *> w *> r) = cfgR l0 n (X ++ Y) (tc T' *> r).
Proof.
  intro H. unfold cfgR, CHr. rewrite rs_app.
  assert (E : rs Y (tc T' *> r) = tc T *> w *> r).
  { rewrite rs_flat, <- Str_app_assoc, H, Str_app_assoc. reflexivity. }
  rewrite E. reflexivity.
Qed.
Fixpoint tokz (cs : list Sym) (z : nat) (acc : list rt) : option (list rt * tailT) :=
  match cs with
  | S1 :: S1 :: S1 :: cs' =>
      match z with
      | O => tokz cs' 0 (T0 :: acc)
      | S z' => tokz cs' 0 (T1 :: repeat Tp z' ++ acc)
      end
  | S0 :: cs' => tokz cs' (S z) acc
  | [] => match z with O => Some (rev acc, tE) | _ => None end
  | [S1] => match z with O => Some (rev acc, t1) | _ => None end
  | [S1; S1] => match z with
                | O => Some (rev acc, t11) | S O => Some (rev acc, t011) | S (S O) => Some (rev acc, t0011)
                | _ => None end
  | _ => None
  end.
Lemma repeat_lpow (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Definition canonF (X : list rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm) && rts_eqb X (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm sm))) &&
          tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
End lin3m3_chain.

Module lin3s9_fdb.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc.
Definition dtrainN (q : nat) : list N :=
  flat_map (fun p => [2%N; N.shiftl 1 (N.of_nat (2 * p + 3))]) (seq 2 (q - 2)).
Lemma map_dtrainN q : map N.to_nat (dtrainN q) = lin3r6_desc.dtrain q.
Proof.
  unfold dtrainN, lin3r6_desc.dtrain. generalize (seq 2 (q - 2)) as l.
  induction l as [|p l IH]; [reflexivity|]. cbn [flat_map map app]. rewrite IH. f_equal. f_equal.
  rewrite lin3r6_desc.tok_pow, N.shiftl_1_l, N2Nat.inj_pow, Nat2N.id. reflexivity.
Qed.
Definition try_fdescB (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some [] =>
          match decodeW Dg T with
          | Some (FO q _, s) =>
            if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
              Some (lm_out (stackN (dtrainN q ++ [2%N; (6 + 3 * s + n)%N]) ++ L0) 2%N (enc (phiOF 1 8%N)) T [], 0%N)
            else None
          | _ => None
          end
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_fdescB_sound c c' k : try_fdescB c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_fdescB]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|discriminate].
  assert (HT : T = tE \/ T = t1).
  { apply orb_prop in ET as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. }
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|x R']|] eqn:E2; try discriminate.
  destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool eqn:EC;
    [|discriminate].
  apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq in E4.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T [] E1 E2)).
  rewrite lm_out_den, stackN_den, map_app, map_dtrainN. cbn [map den].
  rewrite E5, <- (N2Nat.id s), phiOF_eq. change 8%N with (N.of_nat 8). rewrite phiOF_eq.
  pose proof (lin3r6_desc.fdesc_free q T (N.to_nat s) (N.to_nat n) (den L0 0inf) HT E3 ltac:(lia)) as R.
  replace (2 * Lp 1 - 2) with 8 in R by reflexivity.
  replace (N.to_nat (6 + 3 * N.of_nat (N.to_nat s) + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
  apply multistep_evstep_iff in R. destruct R as [t Ht]. exists t. split; [lia|]. exact Ht.
Qed.
End lin3s9_fdb.

Module lin3s9_tok.
Import lin3t_round lin3b1_jump lin3s7_blk lin3s9_fresh.
Local Open Scope N_scope.
Lemma tok_fresh q : 6 + 3 * (2 * LpN q - 2) + 2 = N.shiftl 1 (N.of_nat (2 * q + 3)).
Proof. rewrite shiftl_LpN. pose proof (LpN_pos q). lia. Qed.
Definition tokT (q : nat) (s n : N) : N :=
  if ((n =? 2) && (s =? 2 * lin3e0_fastphi.LpF q - 2))%bool then N.shiftl 1 (N.of_nat (2 * q + 3)) else 6 + 3 * s + n.
Lemma tokT_eq q s n : tokT q s n = 6 + 3 * s + n.
Proof.
  unfold tokT. destruct (N.eqb_spec n 2); destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)); cbn [andb];
    try reflexivity.
  subst. rewrite lin3e0_fastphi.LpF_eq. rewrite <- tok_fresh. reflexivity.
Qed.
End lin3s9_tok.

Module lin3s6_dd.
Import lin3t_round lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3e0_sim7 lin3d28_dd.
Definition try_ddj (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, g) :: (S1, a) :: (S0, b) :: (S1, d) :: (S0, H) :: Rt) =>
          if (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool then
            match ddcontact (enc Dg) with
            | Some Y => Some (lm_out L0 (n + 3) Y tE (pushn S0 (H - 4) Rt), 0%N)
            | None => None
            end
          else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_ddj_sound c c' k : try_ddj c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] sy] RR]. destruct q, sy; cbn [try_ddj]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T t1) eqn:ET; [|discriminate]. apply tail_eqb_eq in ET. subst T.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] H] Rt]]]]]; try discriminate.
  destruct (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool eqn:EC; [|discriminate].
  repeat match type of EC with (_ && _)%bool = true => apply andb_prop in EC as [EC ?] end.
  repeat match goal with Hb : N.eqb _ _ = true |- _ => apply N.eqb_eq in Hb; subst end.
  match goal with Hb : N.leb 4 H = true |- _ => apply N.leb_le in Hb; rename Hb into HH end.
  destruct (ddcontact (enc Dg)) as [Y|] eqn:ED; [|discriminate].
  intro Hs. apply Some_pair_inj in Hs. destruct Hs as [<- <-].
  pose proof (lm_in LL RR n L0 (enc Dg) t1 _ E1 E2) as HE.
  assert (Hx : forall a0 b0 c2 k2, a0 = b0 -> LB b0 c2 k2 -> LB a0 c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den].
  pose proof (dd_sound (enc Dg) Y (den L0 0inf) (N.to_nat n)
                ([S0]^^(N.to_nat (H - 4)) *> den Rt 0inf) ED) as R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|].
  replace (N.to_nat H) with (4 + N.to_nat (H - 4)) by lia. rewrite <- app_lpow_add.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia.
  cbn [tc] in *. exact Ht.
Qed.
End lin3s6_dd.
