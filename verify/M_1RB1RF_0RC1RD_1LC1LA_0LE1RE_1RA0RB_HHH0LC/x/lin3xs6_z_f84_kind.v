(* lin3xs6_z_f84_kind: lin3f84_kind WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f84_kind. *)
From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e107_cfold lin3e111_marg lin3e133_foldv lin3e133_vlife lin3e136_foldv lin3e44_reach lin3e471_margin lin3e471_wake lin3e51_wakef lin3e626_kind lin3e683_fold lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e740_end lin3xs6_z_e740_end lin3e740_train lin3xs6_z_e740_train lin3e741_wake lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3xs6_z_f10_guard lin3f39_nil lin3f39_wake lin3xs6_z_f39_wake lin3f44_endv lin3f44_vnil lin3f78_len lin3f83_kind lin3xs6_z_f83_kind lin3k_phi.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e136_foldv lin3e683_fold lin3e93_sweep.
From L3 Require Import lin3e740_train lin3xs6_z_e740_train lin3e136_foldv lin3e683_fold lin3e626_kind lin3e740_end lin3xs6_z_e740_end lin3f10_guard lin3xs6_z_f10_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e136_foldv lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e136_foldv lin3e51_wakef lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e105_skel lin3e626_kind lin3e740_train lin3xs6_z_e740_train lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e714_train lin3xs6_z_e714_train lin3e740_train lin3xs6_z_e740_train.
From L3 Require Import lin3f39_nil lin3e741_wake lin3e471_wake lin3e471_margin lin3e98_frz0 lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3e626_kind lin3e133_vlife lin3e133_foldv lin3f39_wake lin3xs6_z_f39_wake lin3f44_vnil lin3e93_sweep.
From L3 Require Import lin3f39_wake lin3xs6_z_f39_wake lin3f44_endv.
From L3 Require Import lin3e105_skel lin3f83_kind lin3xs6_z_f83_kind.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f84_kind.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Theorem far_end_train4 r P hh q p b s R :
 rOK r -> trainRoom P q p -> suffix DeathTrain p=den R 0inf ->
 margin r (p4 P) KE hh q b s ->
 exists obj len st q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  (0<=p4 P)%Z /\ margin r (p4 P) KV hh q' b' st /\ q+p+4<=q'<=q+p+8 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 Room Tail H.
 destruct (far_train3 r P hh q p b s ltac:(unfold rOK in R0;lia) Room H) as (a & q' & V & M & Sz).
 do 2 eexists. exists a,q'. eexists.
 split;[exact (sweep_lawCV _ _ _ V)|]. split.
 - rewrite <-Tail,<-(proj1 (rear_matches p _ _ (trainItem p (finishPay P)))). reflexivity.
 - split;[rewrite p4_eq;apply Z.pow_nonneg;lia|split;[exact M|split;[exact Sz|apply lin3f78_len.train_len;unfold trainRoom in Room;lia]]].
Qed.
Theorem wake_end4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix PlainB p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) K1 h' q' b' st /\ y+p+3<=q'<=y+p+4 /\ h'+hh=1 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;lia).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE hh y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 assert (Obj:forall g,fzB (S p) ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;subst hh;[| |lia].
 - destruct (nil_pick y I m M B) as (h0 & Hh0 & NH & Uniq).
   destruct (nil_margin y I (S p) m h0 M B L0 Hh0 NH) as (Low & High & Cost & Next & Ratio).
   set (a:=(KE,[h0],y,(nil_value y I-Z.of_nat (6*Lp (S p)))%Z):sst) in *.
   assert (F:margin r (p4 P) KE 1 y 4 a).
   { split.
     - unfold a,fits. rewrite nil_res by lia. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       rewrite Ratio. unfold keep,frzM. cbn [isV].
       lin3xs6_rel.resc. }
   destruct (train_after r P 1 y p a R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & E & Good).
   exists (fun rr => fzB (S p) ([S0]^^(Nfz (S p)+finishPay P) *> rr)),(length (fzBL (S p) (Nfz (S p)+finishPay P))),d.
   exists 1,(y+p+3). eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[reflexivity|apply lin3f78_len.plain_len;lia]]]]].
   apply (wake_join _ _ _ a);[|exact E].
   intros W G Rp.
   destruct (counted_nil y (S p) I (finishPay P) ltac:(lia) ltac:(lia) Low High Cost W G Rp) as (h & _ & NH' & Run).
   rewrite (Uniq h NH') in Run. exact Run.
 - destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
   assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
   { split.
     - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       unfold keep,frzM in *. cbn [isV] in *.
       lin3xs6_rel.resc. }
   destruct (train_after r P 0 (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & E & Good).
   exists (fun rr => fzB (S p) ([S0]^^(Nfz (S p)+finishPay P) *> rr)),(length (fzBL (S p) (Nfz (S p)+finishPay P))),d.
   exists 0,(S y+p+3). eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[reflexivity|apply lin3f78_len.plain_len;lia]]]]].
   apply (wake_join _ _ _ (woke y (S p) I));[|exact E].
   intros W G Rp.
   exact (counted_head y (S p) I h (finishPay P) ltac:(lia) H1 Low High Cost W G Rp).
Qed.
Theorem end_v4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix FrozenV p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) KE h' q' b' st /\ y+p+2<=q'<=y+p+5 /\ h'=hh /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;lia).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE hh y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 destruct (fzV_fzW (S p) ltac:(lia)) as (YY & EY & FW).
 assert (Obj:forall g,fzW (S p) YY ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-FW,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;subst hh;[| |lia].
 - destruct (nil_pick y I m M B) as (h0 & Hh0 & NH & Uniq).
   destruct (nil_margin y I (S p) m h0 M B L0 Hh0 NH) as (Low & High & Cost & Next & Ratio).
   set (a:=(KE,[h0],y,(nil_value y I-Z.of_nat (6*Lp (S p)))%Z):sst) in *.
   assert (F:margin r (p4 P) KE 1 y 4 a).
   { split.
     - unfold a,fits. rewrite nil_res by lia. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       rewrite Ratio. unfold keep,frzM. cbn [isV].
       lin3xs6_rel.resc. }
   destruct (vtrain_after3 r P 1 y p a R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & h' & q' & E & Good & Sz & HA & _).
   exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))),d.
   exists h',q'. eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[exact (HA eq_refl)|apply (lin3f78_len.frozen_len P p YY EY);lia]]]]].
   apply (wakeV_join _ _ _ _ a);[|exact E].
   intros W G Rp.
   destruct (counted_vnil (S p) YY ltac:(lia) EY y I (finishPay P) ltac:(lia) Low High Cost W G Rp) as (h & _ & NH' & Run).
   rewrite (Uniq h NH') in Run. exact Run.
 - destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
   assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
   { split.
     - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       unfold keep,frzM in *. cbn [isV] in *.
       lin3xs6_rel.resc. }
   destruct (vtrain_after3 r P 0 (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & h' & q' & E & Good & Sz & _ & HA).
   exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))),d.
   exists h',q'. eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[exact (HA eq_refl)|apply (lin3f78_len.frozen_len P p YY EY);lia]]]]].
   apply (wakeV_join _ _ _ _ (woke y (S p) I));[|exact E].
   intros W G Rp.
   exact (counted_vhead (S p) YY ltac:(lia) EY y I h (finishPay P) H1 Low High Cost W G Rp).
Qed.
Theorem far_end_d4 r P kind hh y b N s R :
 rOK r -> 128<=N -> N+2<=P -> 66<=y -> y+N+5<=limit N -> hh<=1 -> farOKd kind KE ->
 suffix kind N=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st r' X' k' h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  rOK r' /\ (0<=X')%Z /\ margin r' X' k' h' q' b' st /\ y+N+2<=q'<=y+N+8 /\ endKind kind hh k' h' /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh OK Tail H.
 assert (X0:(0<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 destruct kind;cbn [farOKd] in OK;try contradiction.
 - destruct (far_end_train4 r P hh y N b s R R0 ltac:(unfold trainRoom;lia) Tail H)
     as (obj & len & st & q' & b' & Run & E & _ & M & Sz & Ln).
   exists obj,len,st,r,(p4 P). exists KV,hh,q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;reflexivity|exact Ln]].
 - destruct (wake_end4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists K1,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|exact Ln]].
 - destruct (end_v4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists KE,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|exact Ln]].
Qed.
