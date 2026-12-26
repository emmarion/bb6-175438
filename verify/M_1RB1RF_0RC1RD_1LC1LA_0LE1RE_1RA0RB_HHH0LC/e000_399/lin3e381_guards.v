From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e255_tick lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e137_cnt lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e257_measured lin3e259_block lin3e376_scalar lin3e259_origin lin3e377_bridge lin3e243_guard lin3e243_range lin3e83_law lin3e35_hcr lin3e378_bounds lin3e237_amount.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma return_guards n :
 let ka:=level n in let irr:=branch n in let k:=pairsB irr 8 0 in
 let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 1<=n -> initialTests n ->
 16*2+2*(ka+7)+2+6+8*t<=4*i /\
 2*(k+124)<=cntA (S n) irr /\ window ka i t 97 /\
 window ka (indexB irr 8 0) (waitB irr 8 0) 33 /\ i0K ka+4<=firstIndex irr (k+60).
Proof.
 intros ka irr k i t N ((E & _) & _). fold ka in E.
 assert (K:5<=ka) by (unfold ka,level;lia).
 assert (P:(7847<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (1024<=4^Z.of_nat ka)%Z in L. lia. }
 assert (J:2*(k+124)<=cntA (S n) irr).
 { pose proof (kL_closed (S n)) as C.
   replace (S n+2) with (4+(n-1)) in C by lia.
   rewrite Nat2Z.inj_add,Z.pow_add_r in C by lia.
   change (4^Z.of_nat 4)%Z with 256%Z in C.
   pose proof (pow4_lin (n-1)). unfold k,pairsB,pairsAt,lin3e368_origin.origin,cntA.
   destruct irr, (Nat.even (S n));lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold i0K,firstIndex,k,pairsB,i,t,indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. pose proof (Nat.div_mod_eq ka 2). destruct irr;lia.
Qed.
Lemma fourteen_shifts n l y g r c :
 1<=n -> initialTests n -> entryOne n l y g r c ->
 series3 (level n) (seedBalance n) 14.
Proof.
 intros N Test (_ & _ & Rt & rs & Len & _ & _ & Al & _) j J.
 pose proof (return_guards n N Test) as (G & _ & W & _).
 set (ka:=level n) in *. set (irr:=branch n) in *.
 set (i:=indexB irr 2 4) in *. set (t:=waitB irr 2 4) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Ne:rs<>[]) by (intro X;rewrite X in Len;discriminate).
 assert (E:seedBalance n=budget3 ka (last rs 0%Z)).
 { unfold seedBalance,incoming3. f_equal.
   pose proof (base_last (lowD ka 3) rs (N.of_nat (y-2)) (balanceAt ka i t)
      (root_ok _ _ _ _ K) Ne (proj1 Al) (proj2 Al)) as A.
   rewrite Len in A. exact A. }
 rewrite E. exact (shift_guard ka i t rs y 97 j K Ne Al W
   ltac:(rewrite Len;lia) ltac:(rewrite Len;lia)).
Qed.
