From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_free lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e137_cnt lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e259_block lin3e243_affine lin3e243_guard lin3e243_range lin3e83_law lin3e35_hcr lin3e237_amount.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift_compose ka r a b :
 shift3 ka a (shift3 ka b r)=shift3 ka (a+b) r.
Proof.
 unfold shift3. induction a as [|a I];[reflexivity|].
 exact (f_equal (scG lam3 (kap3K ka)) I).
Qed.
Theorem renew_series ka i t rs y r u h j p :
 3<=ka -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> 240+100*p+length rs<=17*j ->
 16*length rs+2*(ka+7)+2+6+8*t<=4*i ->
 budget3 ka (last rs 0%Z)=shift3 ka (S u) r ->
 u<=h -> series3 ka r h -> series3 ka r (p+S u).
Proof.
 intros K Ne Al W B D E U F a A.
 destruct (le_dec a u) as [L|L];[exact (F a ltac:(lia))|].
 pose proof (shift_guard ka i t rs y j (a-S u) K Ne Al W ltac:(lia) ltac:(lia)) as H.
 rewrite E, shift_compose in H. replace (a-S u+S u) with a in H by lia. exact H.
Qed.
Lemma guard32 n :
 let ka:=level n in let irr:=branch n in let k:=pairsB irr 8 32 in
 let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 1<=n -> initialTests n ->
 2*(k+64)<=cntA (S n) irr /\
 window ka i t 72 /\ 16*22+2*(ka+7)+2+6+8*t<=4*i.
Proof.
 intros ka irr k i t N ((E & _) & _). fold ka in E.
 assert (K:5<=ka) by (unfold ka,level;lia).
 assert (P:(7847<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (1024<=4^Z.of_nat ka)%Z in L. lia. }
 split.
 { pose proof (kL_closed (S n)) as C.
   replace (S n+2) with (4+(n-1)) in C by lia.
   rewrite Nat2Z.inj_add,Z.pow_add_r in C by lia.
   change (4^Z.of_nat 4)%Z with 256%Z in C.
   pose proof (pow4_lin (n-1)). unfold k,pairsB,pairsAt,lin3e368_origin.origin,cntA.
   destruct irr,(Nat.even (S n));lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold i,t,indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
