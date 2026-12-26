From BusyCoq Require BB62 Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3b2_sim lin3d40_bridge lin3e0_fastphi lin3e108_l1s lin3e115_entry lin3e134_tok lin3e137_cnt lin3e17_val lin3e20_den lin3e212_merge lin3e213_pair lin3e221_blocks lin3e221_loop lin3e221_place lin3e222_pair lin3e25_stop lin3e308_gate lin3e326_convert lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e787_stop lin3e83_law lin3e92_inv lin3k_phi lin3s10_core.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e221_blocks lin3e787_stop lin3b2_sim lin3d40_bridge lin3e20_den lin3e25_stop lin3b1_jump lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e212_merge lin3e213_pair lin3e221_place lin3e222_pair lin3e308_gate lin3e326_tokens lin3e326_convert lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e92_inv lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Definition trainRuns P (w:nat) (Rr:list run) : list run :=
 trainRunsN (dtsN P) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::Rr).
Lemma train_runs P w Rr :
 den (trainRuns P w Rr) 0inf=trainS P (N.of_nat w) (den Rr 0inf).
Proof.
 unfold trainRuns,trainS. rewrite trainRunsN_den,lin3b2_sim.den_app,den_Dd. reflexivity.
Qed.
Definition olderRuns ka (g:nat) (Rr:list run) : list run :=
 rle_cells (lin3s10_core.WOvC (sizeM ka))++(S0,N.of_nat g)::Rr.
Lemma older_runs ka g Rr :
 den (olderRuns ka g Rr) 0inf=olderGap ka g (den Rr 0inf).
Proof.
 unfold olderRuns,olderGap. rewrite WOvR_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma cross_fail ka i t :
 3<=ka -> valOKh ka (i+2) (2+t) -> expOK i (2+t) -> ~enables ka (i+2) t ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z.
Proof.
 intros K V E Bad.
 pose proof (proj2 (crossing_amount ka (i+2) t K V)) as H.
 unfold lin3e308_gate.amount in H.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in H.
 destruct (Z_lt_le_dec (5*(256*Yq ka i (2+t))) (2^pK ka)) as [L|L];[exfalso;exact (Bad (H L))|lia].
Qed.
Definition trailIndex ka h := pairBase ka false h+2.
Lemma slot_index ka h :
 i0K ka+4<=firstIndex false h ->
 4<=trailIndex ka h /\ firstIndex false h=i0K ka+trailIndex ka h /\
 i4K ka (pairBase ka false h)=i0K ka+(trailIndex ka h-2) /\
 i0K ka+(trailIndex ka h-2)+2=firstIndex false h.
Proof. unfold trailIndex,pairBase,i4K. lia. Qed.
Theorem placed_trail n h t w l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Placed w) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (6*Lp (PK ka)))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (6*Lp (PK ka))) [] (trainRuns (PK ka) w Rr)
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & _ & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[rewrite LpF_eq,LpN_eq;lia|].
 unfold walking. rewrite E,<-train_runs.
 replace (N.of_nat (6*Lp (PK ka)+2)) with (N.of_nat (6*Lp (PK ka))+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
Theorem returned_trail n h t m l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Returned m) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (m+3)) [] Rr
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & M & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[exact (ample_trail _ _ K M)|].
 unfold walking. rewrite E.
 replace (N.of_nat (5+m)) with (N.of_nat (m+3)+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
