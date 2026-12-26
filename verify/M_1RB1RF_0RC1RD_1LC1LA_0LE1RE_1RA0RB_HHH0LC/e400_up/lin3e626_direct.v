From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e213_train.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e279_rows lin3e9_ret lin3e223_place lin3e280_gap lin3m2_ahalf lin3e292_room lin3e293_unwind lin3e625_rows lin3e428_rows lin3e426_rows lin3e422_light lin3e233_mark lin3e233_train lin3e366_train lin3e626_kind lin3e626_leaf lin3e77_real lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition directGuard s p q :=
 match s with
 | Swept _ => False
 | DeathTrain => scales3 q p
 | _ => separation q p
 end.
Lemma train_band q p v :
 (p4 (sizeD q p)<=4*Z.of_N (v-2))%Z -> (Z.of_N v<=4*p4 (sizeD q p))%Z ->
 payBand p q (N.to_nat (v-2)).
Proof.
 replace (sizeD q p) with (S (S (S (S (S (p+q)))))) by (unfold sizeD,z3;lia).
 rewrite !fourS. pose proof (four_pos (p+q)). unfold payBand. lia.
Qed.
Local Opaque child_size receipt Vreceipt stopped_rows p4 leafReading.
Theorem direct_closed s p ds ss r t n l Rt c :
 let q:=child_size ds in let rho:=bres (leafReading ds ss r) in
 directGuard s p q -> suffix s p=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r t n l Rt c ->
 exists R R0 Bs b a, suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q (N.to_nat (a-2)) /\ (2<=a)%N /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken t n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 intros q rho G E L T. destruct s;[contradiction| | |].
 - assert (A:scales3 q (S (S p)-2)) by (replace (S (S p)-2) with p by lia;exact G).
   destruct (bounded_rebuild ds ss r t n l Rt (S (S p)) c A E L T)
     as (R & Bs & v & ( (F & Low & H) & Cap) & Ge & Run & Gap).
   unfold bare_size in F,H,Cap. replace (S (S p)-2) with p in F,H,Cap by lia.
   exists R,R,Bs,v,v. rewrite <-train_transition.
   exact (conj F (conj (train_band _ _ _ H Cap) (conj Low (conj Ge (conj Low (conj Run Gap)))))).
 - destruct (receipt_limits _ _ _ _ _ _ _ _ p G L T) as (O & _ & Max & _).
   assert (Z:WOv (S (S p)) *> 0inf=den Rt 0inf) by (rewrite WOv_fzB by lia;exact E).
   destruct (direct_unwind ds ss r t n l Rt p c G Z T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (receipt ds ss r p)). rewrite <-B_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
 - destruct (receipt_limits _ _ _ _ _ _ _ _ p G L T) as (_ & O & _ & Max).
   destruct (V_unwind ds ss r t n l Rt p c G E T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (Vreceipt ds ss r p)). rewrite <-V_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
Qed.
