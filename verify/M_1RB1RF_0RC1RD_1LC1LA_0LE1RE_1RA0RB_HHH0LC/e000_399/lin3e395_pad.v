From L3 Require lin3e44_reach.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e105_skel lin3e111_marg lin3e123_tg lin3e123_chk lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pad_bound t o k hl P c :
 TendF t o k hl P c -> (BQ (qK (fst t))<=2*p4 P)%Z.
Proof.
 intros F. specialize (F 0 ltac:(lia)). destruct t as [[[[k0 h] q] x] b].
 destruct F as [L [_ [E _]]]. change (64<=q) in L.
 rewrite kend_shift in E by lia.
 destruct (kend (k0,h,1,x) o 0) as [[[[j u] s] v]|] eqn:A; [|discriminate].
 pose proof (kend_q1 _ _ _ _ _ _ _ _ _ A). injection E as _ _ Eq _.
 change (BQ q<=2*p4 P)%Z.
 pose proof (BQ_UU q L). change UU with 4294967296%Z in H0.
 pose proof (compare_p4 q P ltac:(lia)). pose proof (BQ_nn q). lia.
Qed.
Theorem small_frontier t xs t1 ss t2 k' hl' q' c' : TG t xs t1 -> Tsegs t1 ss t2 -> TendF t2 true k' hl' q' c' ->
  forall its gs s, Forall2 inItB its xs -> segsOK gs ss -> fitsT s t ->
  exists g' s' rho, (Z.of_N g'<=2*p4 q')%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k', hl', q', rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  intros H1 H2 H3 its gs s HI HG HS.
  destruct (TG_fold t xs t1 H1 its s HI HS) as (s1 & E1 & HS1).
  destruct (Tsegs_ok t1 ss t2 H2 gs s1 HG HS1) as (s2 & E2 & HS2).
  set (g' := Z.to_N (BQ (qK (fst t2)))). pose proof (BQ_nn (qK (fst t2))) as BN.
  assert (Hr : rN g' < 4) by (unfold rN; lia).
  assert (Hg : inGZ g' (rN g', BQ (qK (fst t2)), BQ (qK (fst t2)))) by (unfold inGZ, g'; split; [reflexivity|lia]).
  destruct (Tend_ok s2 t2 true _ g' _ (H3 (rN g') Hr) HS2 Hg) as (s' & E3 & HS').
  exists g', s', (rN g'). split.
  { pose proof (pad_bound _ _ _ _ _ _ H3). unfold g'. lia. } split; [|split; [exact HS'|]].
  - rewrite vsweepY_app, E1. cbn [vsweepY vitemX vobjX vobj]. rewrite E2, E3. reflexivity.
  - intro g. rewrite !itemsV_app. cbn [itemsV objsV]. rewrite !lin3e44_reach.zeros_blank. reflexivity.
Qed.
Theorem small_full t xs ss k' hl' q' c' : cfull t xs ss = Some (k', hl', q', c') -> Forall fzI xs ->
  forall its gs s, Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> fitsT s (toT t) ->
  exists g' s' rho, (Z.of_N g'<=2*p4 (N.to_nat q'))%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k', hl', N.to_nat q', rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  unfold cfull. destruct (cchk t xs) as [t1|] eqn:E1; [|discriminate]. destruct (csegs t1 ss) as [t2|] eqn:E2; [|discriminate].
  intros E3 HF. exact (small_frontier _ _ _ _ _ _ _ _ _ (cchk_ok _ _ _ E1 HF) (csegs_ok _ _ _ E2) (cendF_ok _ _ _ _ _ _ E3)).
Qed.
Theorem small_fold k hl q c xs ss k0 hl0 q0 c0 : cfull4 k hl q c xs ss (k0, hl0, q0, c0) = true -> Forall fzI xs ->
  forall bp its gs s, bp < 4 -> Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> fitsT s ((k, hl, N.to_nat q, bp), c) ->
  exists g' s' rho c', (c0 <= c')%Z /\ (Z.of_N g'<=2*p4 (N.to_nat q0))%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k0, hl0, N.to_nat q0, rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  unfold cfull4. intros H HF bp its gs s Hb HI HG HS. rewrite forallb_forall in H.
  assert (IN : In bp [0; 1; 2; 3]) by (cbn; lia).
  destruct (cfull1_ok _ _ _ _ _ _ _ (H bp IN)) as (c' & Hc & E).
  destruct (small_full _ _ _ _ _ _ _ E HF its gs s HI HG HS) as (g' & s' & rho & Bound & E1 & F1 & E2).
  exists g', s', rho, c'. split; [exact Hc|]. split; [exact Bound|]. split; [exact E1|]. split; [exact F1|exact E2].
Qed.
