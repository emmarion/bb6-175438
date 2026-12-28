(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand e126_to_e133_vlife e126_to_e402_gate e15_to_e17_bval e17_to_e54_endl e50_to_e87_run
 e51_to_e107_sweep e51_to_z07_low e54_to_e90_res e93_to_e191_boundary r2_to_r6_sym r_to_t_count.
From L3 Require lin3e131_frzt1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e131_foldw.
Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e17_val lin3e51_wakef lin3e51_sweepv lin3e93_sweep lin3e107_cfold
 lin3e126_foldz lin3e131_frzt1 lin3e131_frzv3.
Definition mv3Z (n P : Z) : Z := (2 * (n + 1) * (P + 6))%Z.
Lemma mv3_Z n P : mv3Z (Z.of_nat n) (Z.of_nat P) = Z.of_nat (mv3 n P). Proof. unfold mv3Z, mv3. lia. Qed.
Definition isW (s : sst) : bool :=
  match s with
  | (K1, _, _, Iv) => Nat.eqb (bres Iv) 1
  | (KV, _, _, Iv) => (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool
  | _ => false
  end.
Definition pW (s : sst) (p : nat) : nat := if isW s then p else pZ s p.
Definition bnW (s : sst) (p : nat) : N := if isW s then bneed p else bnZ s p.
Definition frz1F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ qz + 1) + 12 * qz + 18 <=? room))%Z
            then Some (K1, [], S q, -2 * Iv - 34 + 8 * p4 q - (room - 6))%Z else None
  | _ => let F := (-2 * Iv - 34 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
         if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + 40 <=? 8 * p4 q) && (cb + 6 <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], q, F - (room - 6))%Z
               else if (F <? -5 * qz)%Z then Some (K1, [1%nat], q, F - (room - 6))%Z else None)
         else None
  end.
Definition frzv3F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in let b := Z.of_nat (bres Iv) in
  match Hd with
  | [hd] => let m := mv3Z (2 * qz) qz in
            if ((Z.of_nat hd <=? 1) && (1 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 24 * qz <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (m + 1) + 12 * qz <=? room))%Z
            then Some (KE, [], q, (- Iv + 3 * b + 4 + 4 * p4 q) / 2 - room)%Z else None
  | _ => let m := mv3Z (2 * qz - 1) qz in let F := ((- Iv + 3 * b + 4 + 2 * p4 q) / 2)%Z in let cb := (4 * (m + 1) + 32 * qz)%Z in
         if ((2 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 64 * qz <=? 4 * p4 q) && (cb <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (q - 1)%nat, F - room)%Z
               else if (F <? -5 * (qz - 1))%Z then Some (KE, [1%nat], (q - 1)%nat, F - room)%Z else None)
         else None
  end.
Definition vfrzW (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.eqb (bres Iv) 1 then (if bchk p g2 then frz1F Hd q Iv p else None) else vfrzZ s p g2
  | (KV, Hd, q, Iv) => if (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool then (if bchk p g2 then frzv3F Hd q Iv p else None) else vfrzZ s p g2
  | _ => vfrzZ s p g2
  end.
Ltac nz0 ::= repeat match goal with H : context[mv3Z (2 * Z.of_nat ?q - 1)] |- _ => replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia
  | H : context[mv3Z (2 * Z.of_nat ?q)] |- _ => replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia end; rewrite ?mv3_Z in *.
Theorem vfrzWC_ok s p g2 s1 : vfrzW s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pW s p))) (Db *> [S0]^^(N.to_nat (g2 - bnW s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pW s p) (N.to_nat (g2 - bnW s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV. unfold vfrzW in HV. unfold pW, bnW, isW. destruct k; try exact (vfrzZC_ok _ p g2 s1 HV).
  - destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV)]. apply Nat.eqb_eq in CO.
    destruct (bchk p g2) eqn:CB; [|discriminate]. destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN). unfold frz1F in HV.
    apply (land_frz K1 Hd q Iv K1 (6 * Lp p - 6) p p (bneed p) g2 s1 Hg2). intro HH. unfold LandsAll. rewrite CO.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (frozen_t1_g1_law_nil p Hp _ (N.to_nat (g2 - bneed p)) HN) HV|lands_hd (frozen_t1_g1_law_hd p Hp _ (N.to_nat (g2 - bneed p)) HN hd) HV|discriminate HH].
  - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV)].
    assert (Hgg : 2 <= bres Iv <= 3) by (apply orb_true_iff in CO as [CO|CO]; apply Nat.eqb_eq in CO; lia).
    destruct (bchk p g2) eqn:CB; [|discriminate]. destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN). unfold frzv3F in HV.
    apply (land_frz KV Hd q Iv KE (6 * Lp p) p p (bneed p) g2 s1 Hg2). intro HH. unfold LandsAll.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (frozen_V_g23_law_nil p Hp _ (N.to_nat (g2 - bneed p)) HN (bres Iv)) HV
      |lands_hd (frozen_V_g23_law_hd p Hp _ (N.to_nat (g2 - bneed p)) HN (bres Iv) hd) HV|discriminate HH].
Qed.
Inductive witem := WO (o : zobj) | WM (h : N).
Definition itemW (it : witem) (r : side) : side := match it with WO o => objZ o r | WM h => mk6 *> [S0]^^(N.to_nat h) *> r end.
Definition ilenW1 (it : witem) : nat := match it with WO o => olenZ1 o | WM h => 6 + N.to_nat h end.
Definition vobjW (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzW s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pW s p)) with Some s2 => vend s2 false (g2 - bnW s p) | None => None end
                    | None => None
                    end
  | _ => vobjZ s o
  end.
Definition vitemW (s : sst) (it : witem) : option sst := match it with WO o => vobjW s o | WM h => vmk s h end.
End lin3e131_foldw.

Module lin3e133_vcell.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3c2_coll lin3e51_blife lin3e93_frz lin3s3_vdesc
 lin3e52_odd lin3e131_frzv3 lin3e133_vlife lin3zg_touch.
Section VCell.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Variable g : nat.
Lemma v_wakes : Wakes Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof. intros [|[|c]] D l m r Hc HD; [exact (life_walk0V p Y Hp EY D l m g r HD)|exact (life_walkV p Y Hp EY D l m g r HD)|lia]. Qed.
Lemma v_dies : Dies Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof.
  intros L r. eapply evstep_trans; [exact (contact7 L [] Y _)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY 3); lia|].
  assert (HW : walk (dstkV p ++ [3]) WdV = Some (enc [2] ++ wtlV p)) by (rewrite walk_app, (walk_dstkV p Hp); reflexivity).
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  unfold CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Theorem vword_t1_g1_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 44 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof. exact (touch1_hd 0 _ _ _ _ ltac:(lia) v_dies h X). Qed.
Theorem vword_t1_g1_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 14 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof. exact (touch1_nil 0 _ _ _ _ ltac:(lia) v_dies X). Qed.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intros Hl Hg HD. unfold fzW.
  eapply evstep_trans; [apply (fcontact l gg (base L m) (stk D) Y _ Hl Hg)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY (l + gg + 4)); lia|].
  assert (HW : walk (dstkV p ++ (l + gg + 4) :: stk D) WdV = Some (enc (inc_head D ++ [l + gg + 2]) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp).
    assert (C : l + gg = 2 \/ l + gg = 3 \/ l + gg = 4) by lia.
    replace (l + gg + 4) with (l + gg + 4 + 0) by lia. replace (l + gg + 2) with (l + gg + 2 + 0) by lia.
    destruct C as [-> | [-> | ->]]; cbn [Nat.add walk Nat.leb nz andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
      (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Theorem vword_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (objV_g23_hd _ _ _ v3_stack gg h X). Qed.
Theorem vword_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (objV_g23_nil _ _ _ v3_stack gg X). Qed.
End VCell.
End lin3e133_vcell.

Module lin3e133_foldv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e82_word lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3e126_dv
 lin3e126_foldz lin3s3_vdesc lin3e131_foldw lin3e133_vlife lin3e133_vcell.
Section FoldV.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition fzWL (x : nat) : list sym := [S1]^^7 ++ flat (T1 :: Y) ++ tc (vTl p) ++ [S0]^^x.
Lemma fzW_L x r : fzW p Y ([S0]^^x *> r) = fzWL x *> r.
Proof. unfold fzW, fzWL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbVL (g : nat) : list sym := trainL (dts p) ++ Dv ++ [S0]^^g.
Lemma fbehindV_L g r : fbehindV p g r = fbVL g *> r.
Proof. unfold fbehindV, fbVL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbVL_len g : length (fbVL g) = tlenN (dtsN p) + (10 + g).
Proof. unfold fbVL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma fzWL_len g : length (fzWL (NV p + g)) = 8 * Lp p + 4 * p + 14 + g.
Proof.
  unfold fzWL. rewrite !length_app, !len_p1, flat_len. pose proof (NV_closed p Hp) as E. unfold clV, vTl in *. rewrite <- EY in E.
  unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
Definition vfrzV (s : sst) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.eqb (bres Iv) 1 then frz1F Hd q Iv p else None
  | (KV, Hd, q, Iv) => if (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool then frzv3F Hd q Iv p else None
  | _ => None
  end.
Theorem vfrzV_ok g s s1 : vfrzV s = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
  n' + clS s1 W' + N.to_nat G' + length (fbVL g) = n + clS s W + N.to_nat G + length (fzWL (NV p + g)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV. unfold vfrzV in HV. destruct k; try discriminate HV.
  - destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|discriminate HV]. apply Nat.eqb_eq in CO. unfold frz1F in HV.
    apply (land_step K1 Hd q Iv K1 (6 * Lp p - 6) _ _ _ _ s1 (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)). intro HH. unfold LandsAll. rewrite CO.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (vword_t1_g1_law_nil p Y Hp EY g) HV|lands_hd (vword_t1_g1_law_hd p Y Hp EY g hd) HV|discriminate HH].
  - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|discriminate HV].
    assert (Hgg : 2 <= bres Iv <= 3) by (apply orb_true_iff in CO as [CO|CO]; apply Nat.eqb_eq in CO; lia). unfold frzv3F in HV.
    apply (land_step KV Hd q Iv KE (6 * Lp p) _ _ _ _ s1 (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)). intro HH. unfold LandsAll.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (vword_V_g23_law_nil p Y Hp EY g (bres Iv)) HV|lands_hd (vword_V_g23_law_hd p Y Hp EY g (bres Iv) hd) HV|discriminate HH].
Qed.
Definition vwordV (s : sst) (g : N) : option sst :=
  match vfrzV s with Some s1 => vobjZ s1 (ZV (dtsN p) g) | None => None end.
End FoldV.
End lin3e133_foldv.

Module lin3e136_foldv.
Import lin3k_phi lin3e93_sweep lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_foldv.
Inductive vitem := VW (it : witem) | VV (p : nat) (g : N).
Definition itemV (it : vitem) (r : side) : side :=
  match it with VW i => itemW i r | VV p g => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r) end.
Fixpoint itemsV (its : list vitem) (r : side) : side := match its with [] => r | it :: t => itemV it (itemsV t r) end.
Definition ilenV1 (it : vitem) : nat := match it with VW i => ilenW1 i | VV p g => 8 * Lp p + 4 * p + 14 + N.to_nat g end.
Fixpoint ilenV (its : list vitem) : nat := match its with [] => 0 | it :: t => ilenV1 it + ilenV t end.
Definition vitemV (s : sst) (it : vitem) : option sst :=
  match it with VW i => vitemW s i | VV p g => if 1 <=? p then vwordV p s g else None end.
Fixpoint vsweepV (s : sst) (its : list vitem) : option sst :=
  match its with [] => Some s | it :: t => match vitemV s it with Some s1 => vsweepV s1 t | None => None end end.
End lin3e136_foldv.

Module lin3f79_pot.
Import lin3k_phi lin3b1_jump lin3e17_val lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e107_sweep lin3e107_cons
 lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e133_foldv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lval.
Definition ivS (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szS (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition rho (s:sst) : nat := let '(k,Hd,q,_) := s in (2*q+length Hd+(if isV k then 0 else 2))%nat.
Definition Phi (s:sst) : Z := 16384*2^(Z.of_nat (rho s)).
Definition Law (s:sst) (len:nat) (s':sst) : Prop := 16*ivS s'+Z.of_nat len<=16*ivS s+Phi s'-Phi s.
Lemma Law_refl s : Law s 0 s.
Proof. unfold Law. lia. Qed.
Lemma Law_trans s a s1 b s2 : Law s a s1 -> Law s1 b s2 -> Law s (a+b) s2.
Proof. unfold Law. lia. Qed.
Lemma p4_gt q : 0<p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_suc q : p4 (S q)=4*p4 q.
Proof. rewrite !p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma phi_ge s : 16384*p4 (szS s)<=Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. unfold Phi. cbn [szS rho].
 assert (p4 q<=2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))).
 { rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma phi_le k Hd q Iv : hok Hd=true -> Phi (k,Hd,q,Iv)<=131072*p4 q.
Proof.
 intro HH. unfold Phi. cbn [rho].
 assert (E:2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))<=2^(2*Z.of_nat q+3)).
 { apply Z.pow_le_mono_r;[lia|]. destruct Hd as [|a [|c t]];[| |discriminate HH];cbn [length];destruct (isV k);lia. }
 rewrite Z.pow_add_r,Z.pow_mul_r,<-p4_eq in E by lia. change (2^3) with 8 in E. lia.
Qed.
Lemma phi_step s s' : (rho s+1<=rho s')%nat -> 2*Phi s<=Phi s'.
Proof.
 intro H. unfold Phi.
 assert (2*2^Z.of_nat (rho s)<=2^Z.of_nat (rho s')).
 { rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma law_key s s' c : (rho s+1<=rho s')%nat -> 16*ivS s'+c-16*ivS s<=16384*p4 (szS s) ->
 16*ivS s'+c<=16*ivS s+Phi s'-Phi s.
Proof. intros H A. pose proof (phi_step s s' H). pose proof (phi_ge s). lia. Qed.
Lemma Ew_ub W : Ew W<=4^Z.of_nat (S (length W))-4.
Proof.
 induction W as [|x v IH].
 - cbn [Ew length]. change (4^Z.of_nat 1) with 4. lia.
 - cbn [Ew length]. rewrite (p4S (S (length v))).
   assert (0<4^Z.of_nat (S (length v))) by (apply Z.pow_pos_nonneg;lia).
   destruct x;cbn [edg];lia.
Qed.
Lemma rep_up k Hd q Iv W G : Rep (k,Hd,q,Iv) W G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (Hne & LW & HH & HE). split;[exact HH|].
 pose proof (Ew_ub W) as U. unfold Eh in HE. rewrite LW in *. rewrite p4_eq.
 rewrite (p4S q) in *. assert (0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=hv Hd) by (destruct Hd as [|a [|b t]];cbn [hv];lia).
 assert (0<=hv Hd*(4*4^Z.of_nat q)) by nia. lia.
Qed.
Lemma low_iv Hd q Iv : hok Hd=true -> -4<=lval Hd q Iv -> -7-4*p4 q<=Iv.
Proof.
Local Transparent lval.
unfold lval,bres. intros HH L.
 pose proof (p4_gt q) as P. rewrite p4_suc in L.
 destruct Hd as [|a [|c t]];cbn [hok hv] in *;[lia| |discriminate].
 apply Nat.leb_le in HH. assert (Z.of_nat a*(4*p4 q)<=4*p4 q) by nia. lia.
Local Opaque lval.
Qed.
Lemma bres_lt Iv : (bres Iv<4)%nat.
Proof. destruct (bres_spec Iv) as (d & _ & B). exact B. Qed.
Ltac brk H :=
 repeat (match type of H with context[match ?x with _ => _ end] => destruct x eqn:? end;try discriminate H).
Ltac props :=
 repeat match goal with
 | E:(_ && _)%bool=true |- _ => apply andb_prop in E;destruct E
 | E:(_ <=? _)%Z=true |- _ => apply Z.leb_le in E
 | E:(_ <? _)%Z=true |- _ => apply Z.ltb_lt in E
 | E:(_ <=? _)%nat=true |- _ => apply Nat.leb_le in E
 | E:(_ <? _)%nat=true |- _ => apply Nat.ltb_lt in E
 end.
Ltac getS H s' := apply (f_equal (fun o => match o with Some x => x | None => s' end)) in H;cbv beta iota in H;subst s'.
Ltac fin HH q :=
 first [cbn [hok] in HH;discriminate HH
 |apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vmk_law s h s' W G : vmk s h=Some s' -> Rep s W G -> Law s (6+N.to_nat h) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vmk in H. cbv zeta in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vend_law s o g s' W G : vend s o g=Some s' -> Rep s W G -> Law s (length (endc o)+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vend in H. cbv zeta in H.
 assert (EL:(length (endc o)<=15)%nat) by (destruct o;cbv;lia). revert EL. generalize (length (endc o)). intros c EL.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vendV_law s g s' W G : vendV s g=Some s' -> Rep s W G -> Law s (10+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vendV in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma cellsB p g2 : bchk p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneed p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intro H. destruct (bchk_ok p g2 H) as (Hp & Hg & _ & HN).
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *. pose proof (Lp_ge p). rewrite LpN_eq. lia.
Qed.
Lemma cellsV p g2 : bchkV p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedV p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkV_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Lemma cellsG p g2 : bchkG p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedG p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkG_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Ltac cells :=
 repeat match goal with
 | E:bchk ?p ?g=true |- _ => pose proof (cellsB p g E);clear E
 | E:bchkV ?p ?g=true |- _ => pose proof (cellsV p g E);clear E
 | E:bchkG ?p ?g=true |- _ => pose proof (cellsG p g E);clear E
 end.
Ltac fin2 HH q :=
 first [cbn [hok] in HH;discriminate HH
 |match goal with |- 16*ivS ?s1+?A<=16*ivS ?s+?B+Phi _-Phi _ =>
    enough (16*ivS s1+(A-B)<=16*ivS s+Phi s1-Phi s) by lia end;
  apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vfrzX_law s p g2 s1 W G : vfrzX s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pX s p) (N.to_nat (g2-bnX s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold vfrzX in H. cbv zeta in H.
 destruct k;cbn [pX bnX kOf isV];[unfold vfrz in H;cbv zeta in H| |];
  brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma wake_cost s room a W G M N :
  wakeK s room=Some a -> Rep s W G -> M<=N+16*Z.of_N room+1000 ->
  16*ivS a+M <= 16*ivS s+N+Phi a-Phi s.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros H HR B.
  unfold wakeK in H. destruct k; try discriminate H.
  destruct (Nat.even (bres Iv)); [|discriminate].
  destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. unfold wakeF in H.
  brk H; props; getS H a; fin2 HH q.
Qed.
Lemma vfrzE_law s p g2 s1 W G : vfrzE s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (p-1) (N.to_nat (g2-bneedG p))))+Phi s1-Phi s.
Proof.
  unfold vfrzE. destruct (bchkG p g2) eqn:CB; [|discriminate].
  intros H HR. refine (wake_cost _ _ _ _ _ _ _ H HR _).
  rewrite fbL_len. pose proof (cellsG _ _ CB). lia.
Qed.
Lemma vfrzZ_law s p g2 s1 W G : vfrzZ s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pZ s p) (N.to_nat (g2-bnZ s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzZ in H. unfold pZ,bnZ,isZ.
 destruct k;try exact (vfrzX_law _ p g2 s1 W G H HR).
 destruct (Nat.eqb (bres Iv) 2) eqn:CO;[|exact (vfrzX_law _ p g2 s1 W G H HR)].
 refine (vfrzE_law _ p g2 s1 W G _ HR). apply Nat.eqb_eq in CO.
 unfold vfrzE,wakeK. rewrite CO. exact H.
Qed.
Lemma vfrzW_law s p g2 s1 W G : vfrzW s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pW s p) (N.to_nat (g2-bnW s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzW in H. unfold pW,bnW,isW.
 destruct k;try exact (vfrzZ_law _ p g2 s1 W G H HR).
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frz1F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frzv3F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzV_law p s s1 W G g : vfrzV p s=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (8*Lp p+4*p+14+g)<=16*ivS s+Z.of_nat (tlenN (dtsN p)+(10+g))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzV in H.
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL.
 pose proof (Lp_ge p) as LG. pose proof (LpN_eq p) as LE.
 destruct k;try discriminate H.
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|discriminate H]. unfold frz1F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|discriminate H]. unfold frzv3F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
Qed.
End lin3f79_pot.

Module lin3f79_base.
(* One sweep counts the cells traversed and bounds the change in potential. *)
Import lin3r_rules lin3c3_marker lin3d25_train lin3e17_val lin3e51_sweepv lin3e93_sweep lin3e107_sweep lin3e107_cfold lin3e126_dv lin3e126_foldz
 lin3e131_foldw lin3e133_vlife lin3e133_foldv lin3e136_foldv lin3f79_pot.
Definition StepOKL (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    (n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len /\ Law s len s').
Lemma StepOKL_intro s obj len s' : StepOKC s obj len s' -> (forall W G, Rep s W G -> Law s len s') -> StepOKL s obj len s'.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1).
  exists W1, G1, n1. exact (conj HR1 (conj R1 (conj E1 (B W G HR)))).
Qed.
Lemma StepOKL_weak s obj len s' : StepOKL s obj len s' -> StepOKC s obj len s'.
Proof.
  intros A W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1 & _).
  exists W1, G1, n1. exact (conj HR1 (conj R1 E1)).
Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros A HR. destruct (A W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & _ & _ & _ & L). exact L. Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1 & L1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2 & L2). exists W2, G2, n2. split; [exact HR2|]. split; [|split;[lia|exact (Law_trans _ _ _ _ _ L1 L2)]].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKL_mk s h s' : vmk s h = Some s' -> StepOKL s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intro H. exact (StepOKL_intro _ _ _ _ (StepOKC_mk s h s' H) (fun W G HR => vmk_law s h s' W G H HR)). Qed.
Lemma vendC_okL s o g s' : vend s o g = Some s' -> StepOKL s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof. intro H. exact (StepOKL_intro _ _ _ _ (vendC_ok s o g s' H) (fun W G HR => vend_law s o g s' W G H HR)). Qed.
Lemma vendVC_okL s g s' : vendV s g = Some s' -> StepOKL s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof. intro H. exact (StepOKL_intro _ _ _ _ (vendVC_ok s g s' H) (fun W G HR => vendV_law s g s' W G H HR)). Qed.
Lemma StepOKL_id s : StepOKL s (fun r => r) 0 s.
Proof. refine (StepOKL_intro _ _ _ _ _ (fun _ _ _ => Law_refl s)). intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|lia]. Qed.
Lemma vtrainC_okL hs : forall s s', vtrain s hs = Some s' -> StepOKL s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H; [apply Some_inj in H; subst s'; exact (StepOKL_id s)|].
  destruct (vmk s h) as [s1|] eqn:E; [|discriminate]. exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
(* an event that turns one object into another, and its composition with the step over what it leaves *)
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop := forall W G, Rep s W G ->
  (forall l n r, exists W' G' n', Rep a W' G' /\ cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
     n' + clS a W' + N.to_nat G' + B = n + clS s W + N.to_nat G + A) /\
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros F S W G HR l n r. destruct (F W G HR) as (R & L). destruct (R l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (S W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - unfold Law in *. split; lia.
Qed.
(* what a frozen word leaves: a train and an end *)
Lemma fbL_okL p g u v a : vtrain u (dtsN p) = Some v -> vend v false g = Some a ->
  StepOKL u (fun r => trainR (map N.to_nat (dtsN p)) (lin3e50_btrain.Db *> [S0]^^(N.to_nat g) *> r)) (length (fbL p (N.to_nat g))) a.
Proof. intros H K. rewrite fbL_len. exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL _ _ _ H) (vendC_okL _ _ _ _ K)). Qed.
(* the step over a frozen word, from the run and the law of its first event *)
Theorem frozen_okL s p k m g u v a :
  (forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep u W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e51_wakef.fzB p ([S0]^^(N.to_nat m) *> r)) -[tm]->*
    cfgS u W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN k)) (lin3e50_btrain.Db *> [S0]^^(N.to_nat g) *> r)) /\
    n' + clS u W' + N.to_nat G' + length (fbL k (N.to_nat g)) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat m))) ->
  (forall W G, Rep s W G -> (16 * ivS u + Z.of_nat (length (fzBL p (N.to_nat m))) <= 16 * ivS s + Z.of_nat (length (fbL k (N.to_nat g))) + Phi u - Phi s)%Z) ->
  vtrain u (dtsN k) = Some v -> vend v false g = Some a ->
  StepOKL s (fun r => lin3e51_wakef.fzB p ([S0]^^(N.to_nat m) *> r)) (length (fzBL p (N.to_nat m))) a.
Proof.
  intros R L E K. refine (first_join _ _ _ _ _ _ _ _ (fbL_okL k g u v a E K)).
  intros W G HR. exact (conj (R W G HR) (L W G HR)).
Qed.
Lemma vobjXC_okL s o s' : vobjX s o = Some s' -> StepOKL s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  intro H. destruct o as [gs g|p g2|hs g]; cbn [vobjX vobj] in H.
  - destruct (vtrain s gs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL gs s s1 E1) (vendC_okL s1 true g s' H)).
  - destruct (vfrzX s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pX s p))) as [s2|] eqn:E2; [|discriminate].
    exact (frozen_okL s p _ g2 _ s1 s2 s' (vfrzXC_ok s p g2 s1 E1) (fun W G => vfrzX_law s p g2 s1 W G E1) E2 H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendC_okL s1 false g s' H)).
Qed.
Lemma vobjZC_okL s o s' : vobjZ s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; [exact (vobjXC_okL s (OA gs g) s' H)| |exact (vobjXC_okL s (OT hs g) s' H)|]; cbn [vobjZ] in H.
  - destruct (vfrzZ s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pZ s p))) as [s2|] eqn:E2; [|discriminate].
    exact (frozen_okL s p _ g2 _ s1 s2 s' (vfrzZC_ok s p g2 s1 E1) (fun W G => vfrzZ_law s p g2 s1 W G E1) E2 H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendVC_okL s1 g s' H)).
Qed.
Lemma vobjWC_okL s o s' : vobjW s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; try exact (vobjZC_okL s _ s' H). cbn [vobjW] in H.
  destruct (vfrzW s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pW s p))) as [s2|] eqn:E2; [|discriminate].
  exact (frozen_okL s p _ g2 _ s1 s2 s' (vfrzWC_ok s p g2 s1 E1) (fun W G => vfrzW_law s p g2 s1 W G E1) E2 H).
Qed.
Lemma vitemVC_okL s it s' : vitemV s it = Some s' -> StepOKL s (itemV it) (ilenV1 it) s'.
Proof.
  intro H. destruct it as [[o|h]|p g]; [exact (vobjWC_okL s o s' H)|exact (StepOKL_mk s h s' H)|].
  cbn [vitemV] in H. destruct (1 <=? p) eqn:E; [|discriminate]. apply Nat.leb_le in E. destruct (fzV_fzW p E) as (Y & EY & EF).
  unfold vwordV in H. destruct (vfrzV p s) as [s1|] eqn:E1; [|discriminate].
  refine (first_join _ _ _ _ _ _ _ _ (vobjZC_okL s1 _ s' H)). intros W G HR. cbn [itemV ilenV1 objZ olenZ1]. split.
  - intros l n r. destruct (vfrzV_ok p Y E EY (N.to_nat g) s s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1). exists W1, G1, n1.
    rewrite fbVL_len, (fzWL_len p Y E EY) in C1. rewrite EF, dts_dtsN. split; [exact HR1|]. split; [exact R1|lia].
  - pose proof (vfrzV_law p s s1 W G (N.to_nat g) E1 HR). lia.
Qed.
Lemma full_motionL s gs y d : vobj s (OA gs y)=Some d -> StepOKL s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro E. cbn [olen]. rewrite Nat.add_0_r. exact (vobjXC_okL s (OA gs y) d E). Qed.
Lemma sweepM_lawCV its : forall s s', vsweepV s its=Some s' -> StepOKL s (itemsV its) (ilenV its) s'.
Proof.
 induction its as [|it t IH];intros s s' H;cbn [vsweepV] in H.
 - exact (vtrainC_okL [] s s' H).
 - destruct (vitemV s it) as [s1|] eqn:E;[|discriminate]. exact (StepOKL_trans _ _ _ _ _ _ _ (vitemVC_okL _ _ _ E) (IH s1 s' H)).
Qed.

(* The early train proofs only need conservation. Forgetting the potential
   avoids a second induction over the same words and frozen transitions. *)
Lemma vobjXC_ok s o s' : vobjX s o = Some s' -> StepOKC s (fun r => objsV [o] r) (olen1 o) s'.
Proof. intro H. exact (StepOKL_weak _ _ _ _ (vobjXC_okL _ _ _ H)). Qed.
Lemma vobjZC_ok s o s' : vobjZ s o = Some s' -> StepOKC s (objZ o) (olenZ1 o) s'.
Proof. intro H. exact (StepOKL_weak _ _ _ _ (vobjZC_okL _ _ _ H)). Qed.
Lemma sweep_lawCV its s s' : vsweepV s its = Some s' -> StepOKC s (itemsV its) (ilenV its) s'.
Proof. intro H. exact (StepOKL_weak _ _ _ _ (sweepM_lawCV _ _ _ H)). Qed.
End lin3f79_base.
