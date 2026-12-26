From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e39_inst lin3e223_place lin3e227_relay lin3e228_loop lin3e228_two lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e221_loop lin3e223_cycle lin3e237_amount lin3e238_cross lin3e239_edge lin3e239_band lin3e241_size lin3e197_span lin3e242_fall lin3e242_down lin3e227_above lin3e25_body lin3e235_link lin3e242_back lin3e237_affine lin3e237_cycle lin3e229_test lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma triple_length ka i t rs y :
 length (rsOf (triple ka i t rs y))=S (S (length rs)).
Proof.
 destruct (fresh_step ka (balanceAt ka i t) rs y) as (_ & A & B).
 destruct (after_two ka (nextEight i) (twoExtra t) _ A) as (_ & _ & _ & L & _).
 exact (eq_trans L (f_equal S B)).
Qed.
Theorem resume4 n N k i t l rs y h r g tail c j w :
 let ka:=level n in let b:=thrice fourMore k in
 let z:=thrice nextEight i in let v:=thrice twoExtra t in
 let st:=triple ka i t rs y in let rs':=after3 ka i t rs y in
 let q:=even4 ka in let p:=depositSize n in let D:=debt4 ka r h in let B:=mass4 ka r h in
 lin3e36_res.i0K ka+3<=2*b -> z+16=2*b+1 -> 2*fourMore b<=N ->
 lin3e228_loop.window ka z v j -> rs<>[] -> ready4 ka i t rs y ->
 passesU ka w (balanceAt ka z v) st -> Fin tail ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 fell4 n N k i t l rs y h r g tail c ->
 length rs'=S (S (length rs)) /\
 exists a y' g' Rt dst,
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (Z.of_nat y'=credit4 q p D B /\ p4 (odd4 n)<=Z.of_nat y')%Z /\
 (Z.of_nat g'=rest4 q p D g /\ 16*p4 (odd4 n)<=Z.of_nat g')%Z /\
 savedRear y' (lin3e197_span.behind (odd4 n) g' tail)=den Rt 0inf /\
 synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2))=(lam3*r+kap3K ka)%Z /\
 c -[tm]->+ dst /\
 Loop n N (fourMore b) (nextEight z) (twoExtra v) l Rt (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka b z v st rs' q p D B I J K W Ne H Pass R Sync
   (u0 & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y &
   (_ & _ & _ & S0a & Eq) & _ & y' & g' & A & U & ->).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne H)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka in E. fold st in E. unfold passesU in Pass. rewrite E in Pass. destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct H as (_ & _ & _ & HA & F).
 set (a:=deposit s m inc) in *.
 assert (Y0:2<=y').
 { change (Z.of_nat y'=credit4 q p D B /\ p4 (odd4 n)<=Z.of_nat y')%Z in A.
   pose proof (compare_p4 1 (odd4 n) ltac:(unfold odd4;lia)) as Z0.
   change (4<=p4 (odd4 n))%Z in Z0. clear - Z0 A. lia. }
 assert (A0:(2<=a)%N) by (unfold a,deposit,bigToken;lia).
 destruct (return4 n N b z v l st u x Bs a y' g' tail j I J K W HA F C L T A0 Y0 Cap R)
   as (Rt & Rear & P).
 unfold resumed in P. cbv zeta in P. rewrite as_fresh in P.
 destruct P as (Len & _ & mid & dst & token & _ & Run & Walk & Loop0).
 split;[exact (eq_trans Len (triple_length _ _ _ _ _))|].
 exists a. exists y',g',Rt,dst. split;[exact Gate|]. split;[exact A|]. split;[exact U|].
 split;[exact Rear|]. rewrite X.
 replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by lia.
 exact (conj S0a (conj (Eq Sync) (conj (progress_trans _ _ _ _ Run Walk) Loop0))).
Qed.
