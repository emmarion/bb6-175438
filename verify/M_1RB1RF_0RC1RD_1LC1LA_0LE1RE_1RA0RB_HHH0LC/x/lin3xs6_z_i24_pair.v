(* lin3xs6_z_i24_pair: lin3i24_pair WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i24_pair. *)
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e105_skel lin3e107_skel lin3e107_sweep lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e723_word lin3e723_train lin3e723_intro lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i24_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
Lemma frozen_plain r X q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=frzroom KV p<=64*X)%Z ->
 bchkV p g=true -> margin r X KV 0 q 1 s ->
 exists a,vfrzX s p g=Some a /\ margin r X KE 1 (q-1) 5 a.
Proof.
 intros Pos A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KV,0,q,1)=Some (KE,1,q-1,5)) by reflexivity.
 destruct (vfrzX_mg KV Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,frzM in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma train_any r P h q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (Pnx P)) KE h q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (Pnx P)) KE h (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A B] & C).
 destruct D as (L & Q & _).
 set (j:=2*P+1). assert (J:j<=Pnx P) by (unfold j,Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE h q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (Pnx P) KE h j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j;lia) V).
Qed.
Lemma false_any r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 h (q+2) (rN g) a.
Proof.
 intros Pos A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,h,q,2) false (rN g)=Some (K1,h,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem word_plain r P q s g :
 (1<=r)%Z -> ChSz P -> wideEnough P q -> 65<=q -> priceB P g ->
 margin r (p4 (Pnx P)) KV 0 q 1 s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\
  margin r (p4 (Pnx P)) K1 1 (q+2*P+3) (residueB P g) a.
Proof.
 intros Pos Word W Q65 Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_frozen P M) as T.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (frozen_plain r _ q (2*P+3) s g Pos F Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 assert (W1:wideEnough P (q-1)).
 { unfold wideEnough in *. split;[lia|]. split;lia. }
 destruct (train_any r P 1 (q-1) v Pos W1 J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 assert (D1:q-1+(2*P+2)<=limit (2*P+1)) by (clear -D;lia).
 pose proof (small_cost (2*P+1) (q-1+(2*P+2)) ltac:(lia) D1) as B1.
 destruct (false_any r _ 1 (q-1+(2*P+2)) u (g-frozenCost P)%N Pos F ltac:(lia) (Z.le_trans _ _ _ B1 U)
   ltac:(lia) G) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+2*P+3) with (q-1+(2*P+2)+2) by lia. exact K.
Qed.
