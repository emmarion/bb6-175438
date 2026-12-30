From L3 Require Import b2_to_s3_walk c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e17_word lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

(* Both modes follow the same logical register through a block.
   A t1 register has already taken the first round, using four zeros. *)
Definition fsP (F : fam) : nat := match F with FO P _ | FE P _ | FVE P | FVO P => P end.
Definition ahead (a:bool) : N := if a then 1 else 0.
Definition trainEnd (a:bool) := if a then t1 else tE.
Definition trainValue a F xm LP rho := vOf F xm LP rho - ahead a.
Definition trainReady (a:bool) (F:fam) (b:ps) : bool :=
  match F with
  | FO P T | FE P T =>
    if a then match T,b with t1,pDp => Nat.leb 2 P | _,_ => false end
    else match T with tE => true | _ => false end
  | _ => false end.
Lemma ready_spec a F b : trainReady a F b=true ->
  (F=FO (fsP F) (trainEnd a) \/ F=FE (fsP F) (trainEnd a)) /\
  (a=true -> (2<=fsP F)%nat /\ b=pDp) /\ trainReady a (famS F) pDp=true.
Proof.
  destruct F as [P []|P []| |],a; try discriminate.
  all: try (cbn; intuition congruence).
  all: destruct b; try discriminate; cbn [trainReady fsP famS trainEnd];
    intro E; apply Nat.leb_le in E; repeat split; auto; try discriminate; apply Nat.leb_le; lia.
Qed.
Definition readInv a F s (f:fstate) :=
  let '(LP,xm,rho,Dv,b):=f in
  LP=LpN (fsP F) /\ s+ahead a=vOf F xm LP rho /\ InvB (fsP F) rho Dv b /\ trainReady a F b=true.
Definition cacheInv a F s f := match f with Some st => readInv a F s st | None => True end.
Definition trainInv a F s f := famOK F /\ s<=maxSN F /\ readInv a F s f.
Definition trainCfg l0 n F s R :=
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf).

Definition readTrain a F s : option fstate :=
  let P:=fsP F in
  let LP:=lin3e0_fastphi.LpF P in
  let V:=s+ahead a in
  let xm:=match F with FO _ _ => (V <=? LP) | _ => true end in
  let rho:=match F with FO _ _ => if xm then V-1 else V-LP-1 | _ => V end in
  if (rho <? LP) && (vOf F xm LP rho =? V) && Nat.ltb 0 P then
    let W:=lin3e1b_fastphi2.blkW2 P rho in
    let b:=last W pA in
    if nfb (removelast W) && isDDp b && trainReady a F b then Some (LP,xm,rho,sD W,b) else None
  else None.
Lemma readTrain_ok a F s : cacheInv a F s (readTrain a F s).
Proof.
  unfold readTrain. rewrite lin3e0_fastphi.LpF_eq. cbv zeta.
  destruct ((_ <? _) && (_ =? _) && _)%bool eqn:G; [|exact I].
  apply andb_prop in G as [G P]. apply andb_prop in G as [R E]. apply N.ltb_lt in R. apply N.eqb_eq in E.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (nfb _ && isDDp _ && trainReady _ _ _)%bool eqn:B; [|exact I].
  apply andb_prop in B as [B T]. apply andb_prop in B as [W D].
  split; [reflexivity|]. split; [symmetry;exact E|]. split; [|exact T].
  apply ana_inv_core; [exact R|now rewrite P,W,D].
Qed.

(* Decrementing u y D' writes u (pinc y) B. Its one extra cell
   accounts for the fourth zero consumed by the contact round. *)
Lemma marked_round w : NF w -> w<>[] -> okW (w++[pDp]) ->
  let v := valW (w++[pDp]) in let Y := blkN (S (length w)) (v-1) in
  cellsW Y = cellsW (w++[pDp])+1 /\ 1<=v /\
  forall F xm l n r,
   cfgR l n (enc (preD F xm ++ dg w ++ [0%nat])) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^4 *> r) -[tm]->+
   cfgR l (3+n) (enc (preD F xm ++ dg Y ++ [0%nat])) (tc t1 *> r).
Proof.
  intros Hn Hne Hok. destruct (exists_last Hne) as (u & y & ->).
  apply NF_app in Hn as [Hu Hy]. pose proof (Forall_inv Hy) as F. cbv beta in F.
  rewrite <- app_assoc in *. cbn [app] in *.
  assert (G : okG (u ++ [pinc y; pB])).
  { apply (okG_swap u [y; pDp] _ Hu (okW_okG _ Hok)).
    destruct y; try discriminate; vm_compute; split; congruence. }
  destruct (okG_blk _ G) as (B & _ & E).
  assert (D : (idx (u ++ [pinc y; pB]) + 1 = valW (u ++ [y; pDp]))%N).
  { pose proof (val_mid u [pinc y; pB] [y; pDp] eq_refl) as V.
    unfold idx. rewrite fex_app in B |- * by exact Hu.
    destruct y; try discriminate; cbn in V, B |- *; lia. }
  rewrite !length_app in E |- *. cbn [length] in E |- *.
  replace (S (length u + 1)) with (length u + 2)%nat by lia.
  cbv zeta. rewrite <- D, N.add_sub, E.
  split; [rewrite !cellsW_app; destruct y; try discriminate; cbn; lia|]. split; [lia|].
  intros Fam xm l n r.
  destruct (preD Fam xm) as [|z U] eqn:Q; [destruct Fam;discriminate|].
  assert (V : z=2%nat /\ Forall (fun i => (i<=1)%nat) U).
  { destruct Fam,xm; injection Q as <- <-; repeat constructor. }
  destruct V as [-> V].
  pose proof (lin3e17_word.wcontact U (u++[y]) l n r V
    (lin3e17_word.NF_noBp _ (proj2 (NF_app _ _) (conj Hu Hy)))) as R.
  rewrite <- app_assoc in R.
  apply (R (u++[pinc y;pB]) false true).
  apply (lin3e17_word.rndc_NF_nc u Hu). destruct y; try discriminate; reflexivity.
Qed.

(* At tE the marker itself encodes the appended digit. At t1 one
   contact round writes the decremented word and consumes four zeros. *)
Lemma arrive a F P xm w rho H l n r :
  (F=FO (S P) (trainEnd a) \/ F=FE (S P) (trainEnd a)) ->
  NF w -> w<>[] -> length w=P -> okW (w++[pDp]) -> valW (w++[pDp])=rho ->
  4*ahead a<=H ->
  let s := trainValue a F xm (LpN (S P)) rho in
  s+ahead a = vOf F xm (LpN (S P)) rho /\ s<=maxSN F /\
  cfgR l n (enc (preD F xm ++ dg w ++ [0%nat]))
    (tc (trainEnd a) *> [S0]^^2 *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->*
  cfgR l (N.to_nat (3*ahead a)+n) (enc (fst (phiFN F s)))
    (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat (H-4*ahead a)) *> r).
Proof.
  intros Family Nw Hw <- Ok <- HH. unfold trainValue. cbv zeta.
  destruct (okW_blk _ Ok) as [B E]. rewrite length_app, Nat.add_comm in B,E.
  change (length [pDp]) with 1%nat in B,E. cbn [Nat.add] in B,E.
  pose proof (vOf_max _ _ _ xm _ Family B) as M.
  destruct a; cbn [trainEnd ahead] in Family,HH |- *.
  - destruct (marked_round _ Nw Hw Ok) as (_ & V & R).
    pose proof (vOf_ge F xm (LpN (S (length w))) (valW (w++[pDp]))).
    split;[lia|]. split;[lia|].
    rewrite <- vOf_sub by lia. rewrite (block_digits _ _ _ xm (valW (w++[pDp])-1) Family ltac:(lia)).
    rewrite (lin3e17_word.lpow_split 4 H) by exact HH.
    apply progress_evstep. exact (R F xm l n _).
  - rewrite !N.sub_0_r, N.add_0_r. split;[reflexivity|]. split;[exact M|].
    rewrite (block_digits _ _ _ _ _ Family B), E, dg_app.
    rewrite (mark_ident _ tE 2 (dgt 2 ++ [T0]) tE _ _ _ eq_refl).
    change (dgt 2 ++ [T0]) with (enc [2%nat;0%nat]). rewrite <- enc_app.
    cbn [fst snd]. rewrite <- !app_assoc. apply evstep_refl.
Qed.

Lemma physical_cells a P rho D b W :
  InvB P rho D b -> (a=true -> (2<=P)%nat /\ b=pDp) ->
  okW W -> length W=P -> valW W=rho ->
  cellsW (blkN P (rho-ahead a)) = cellsW W + ahead a.
Proof.
  intros (w & O & Nw & L & V & _) B O' L' V'.
  destruct (okW_blk _ O') as [_ E]. rewrite L', V' in E.
  destruct a; cbn [ahead]; [|now rewrite N.sub_0_r,N.add_0_r,E].
  destruct (B eq_refl) as [P2 ->].
  destruct (okW_blk _ O) as [_ Ew]. rewrite length_app, Nat.add_comm in Ew.
  change (length [pDp]) with 1%nat in Ew. cbn [Nat.add] in Ew. rewrite L,V in Ew.
  destruct (marked_round _ Nw ltac:(intro H;rewrite H in L;cbn in L;lia) O) as [C _].
  rewrite L,V, <-Ew,E in C. exact C.
Qed.
(* In the first gap we execute k−ahead rounds. The shifted register
   starts one cell longer when ahead is one, so the jump always leaves
   two zeros before the marker. The contact restores the same offset. *)
Lemma train_block a F s LP xm rho D b G H R k rho' D' l n :
  trainInv a F s (LP,xm,rho,D,b) ->
  fastStep8 (fsP F) rho D b (G+4*ahead a)=Some (k,rho',D') -> 4*ahead a<=H ->
  let LP' := 4*LP+1 in let s' := trainValue a (famS F) xm LP' rho' in
  trainInv a (famS F) s' (LP',xm,rho',D',pDp) /\
  trainCfg l n F s ((S0,G)::(S1,6)::(S0,H)::R) -[tm]->*
  trainCfg l (N.to_nat (3*k)+n) (famS F) s' (pushn S0 (H-4*ahead a) R).
Proof.
  intros (HF & Hs & -> & Hv & I & A) Step HH.
  destruct (ready_spec _ _ _ A) as (Fam & B & A').
  destruct (fastStep8_core _ _ _ _ _ _ _ _ I Step) as
    (W & w & O & L & V & O' & Nw & L' & V' & C & HG & K & _ & Ow & Vw).
  destruct (fastStep8_ok _ xm _ _ _ _ 0 _ _ _ I Step) as [_ I'].
  set (P:=fsP F) in *.
  assert (Next : famS F=FO (S P) (trainEnd a) \/ famS F=FE (S P) (trainEnd a))
    by (destruct Fam as [E|E];rewrite E;auto).
  assert (Ps : fsP (famS F)=S P) by (unfold P;destruct F;reflexivity).
  assert (Ne : w<>[]) by (destruct I as (u & _ & _ & E & _); intros ->; cbn in L'; lia).
  set (j:=k-ahead a).
  assert (Small:ahead a<=1) by (destruct a;cbn [ahead];lia).
  destruct (arrive a _ _ xm w _ _ l (3*N.to_nat j+n) (den R 0inf) Next Nw Ne L' Ow Vw HH) as (E & M & End).
  split.
  - split; [destruct Next as [->| ->];destruct a;cbn;auto|]. split;[exact M|].
    cbn [readInv]. rewrite Ps. exact (conj eq_refl (conj E (conj I' A'))).
  - destruct (okW_blk _ O) as [BW _]. rewrite L,V in BW.
    destruct (okW_blk _ O') as [Bw Ew]. rewrite L' in Bw,Ew.
    assert (Es:s=vOf F xm (LpN P) (rho-ahead a)) by (rewrite vOf_sub by lia;lia).
    assert (Et:s-j=vOf F xm (LpN P) (valW w)).
    { replace (valW w) with (rho-k) by lia. rewrite vOf_sub by lia. unfold j;lia. }
    assert (Hj:j<=s) by (pose proof (vOf_ge F xm (LpN P) rho); unfold j;lia).
    assert (Used:usedFN F s j+2=G).
    { unfold usedFN. rewrite Et,Es, (block_cells _ _ _ _ _ Fam Bw),
        (block_cells _ _ _ xm (rho-ahead a) Fam ltac:(lia)), Ew,
        (physical_cells _ _ _ _ _ _ I B O L V). unfold j. lia. }
    destruct (phi_jump_N F s j G l n (mk6 *> [S0]^^(N.to_nat H) *> den R 0inf)
      HF Hs Hj ltac:(lia)) as (t & _ & J).
    replace (G-usedFN F s j) with 2 in J by lia.
    rewrite Et,(block_digits _ _ _ _ _ Fam Bw),Ew in J.
    unfold trainCfg. cbn [den]. rewrite pushn_den.
    eapply evstep_trans;[exact (without_counter _ _ _ _ J)|].
    rewrite preD_S in End.
    replace (N.to_nat (3*ahead a)+(3*N.to_nat j+n))%nat with (N.to_nat (3*k)+n)%nat in End
      by (unfold j;lia). exact End.
Qed.
