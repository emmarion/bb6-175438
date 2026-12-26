From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e626_direct lin3e277_rows lin3e279_rows lin3e280_gap lin3e293_unwind lin3e422_light lin3e426_rows lin3e625_rows lin3e626_kind lin3i14_e626_kind lin3e626_leaf lin3e77_real lin3e628_space lin3e628_mark lin3e628_train lin3e628_ratio lin3e628_bill lin3e628_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3m2_ahalf lin3e9_ret lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_direct_closed s p ds ss r t n l Rt c :
 let q:=child_size ds in let rho:=bres (leafReading ds ss r) in
 stableSize s p q -> suffix s p=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r t n l Rt c ->
 exists R R0 Bs b a, suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q (N.to_nat (a-2)) /\ (2<=a)%N /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken t n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 intros q rho G E L T. unfold stableSize in G. destruct s;cbn [slack] in G;[destruct G as [F _];exact (False_rect _ F)| | |].
 - assert (A:wide_scales3 q (S (S p)-2)) by (replace (S (S p)-2) with p by lia;unfold wide_scales3;lia).
   destruct (wide_bounded_rebuild ds ss r t n l Rt (S (S p)) c A E L T)
     as (R & Bs & v & ( (F & Low & H) & Cap) & Ge & Run & Gap).
   unfold bare_size in F,H,Cap. replace (S (S p)-2) with p in F,H,Cap by lia.
   exists R,R,Bs,v,v. rewrite <-train_transition.
   exact (conj F (conj (train_band _ _ _ H Cap) (conj Low (conj Ge (conj Low (conj Run Gap)))))).
 - assert (Scale:wide_separation q p) by (unfold wide_separation;lia).
   destruct (wide_receipt_limits _ _ _ _ _ _ _ _ p Scale L T) as (O & _ & Max & _).
   assert (Z:WOv (S (S p)) *> 0inf=den Rt 0inf) by (rewrite WOv_fzB by lia;exact E).
   destruct (wide_direct_unwind ds ss r t n l Rt p c Scale Z T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (receipt ds ss r p)). rewrite <-B_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
 - assert (Scale:wide_separation q p) by (unfold wide_separation;lia).
   destruct (wide_receipt_limits _ _ _ _ _ _ _ _ p Scale L T) as (_ & O & _ & Max).
   destruct (wide_V_unwind ds ss r t n l Rt p c Scale E T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (Vreceipt ds ss r p)). rewrite <-V_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
Qed.
