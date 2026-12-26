From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e30_carry lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e227_relay lin3e230_fire lin3e230_loop lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e237_affine lin3e237_amount.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e237_meet lin3e237_cycle lin3e242_step lin3e229_test lin3e236_stack lin3e243_walk lin3e223_cycle lin3e228_loop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition carries3 ka r z z' :=
 forall X:N, AscV (front3 ka) (Z.of_N X) r z X z'.
Theorem carry_return n N k i t l rs y r c j w z z' Rt :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let v:=thrice twoExtra t in
 let st:=triple ka i t rs y in let rs':=after3 ka i t rs y in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u v j -> rs<>[] -> ready4 ka i t rs y ->
 passesU ka w (balanceAt ka u v) st ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r ->
 carries3 ka r z z' ->
 linked3 ka N k i t l (runsZ (front3 ka) z Rt) rs y c ->
 length rs'=S (S (length rs)) /\
 exists a dst,
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2))=scG lam3 (kap3K ka) r /\
 c -[tm]->+ dst /\
 Loop n N (fourMore b) (nextEight u) (twoExtra v) l
   (runsZ (front3 ka) z' Rt) (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka b u v st rs' I J K W Ne H Pass Sync Bal Asc
   (g & gf & p & x & Bs & rho & m & s & inc & E & C & L & T & M & Y &
   (_ & D & _ & S0a & Eq) & ->).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne H)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka in E. fold st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct H as (_ & _ & _ & HA & F).
 set (a:=deposit s m inc) in *.
 pose proof (eq_trans D Bal) as G. rewrite G in Eq.
 destruct (climb_walk (front3 ka) (relayLeft ka N b u v l) Bs s (inc+m)%N _ r z a z' Rt
    T (proj1 (proj1 M)) G (Asc a)) as (extra & a0 & R0 & B & A & Rear & P).
 destruct (stacked_loop n N b u v l st p x Bs a (runsZ (front3 ka) z' Rt) j
    extra a0 R0 I J K W HA F C L T B A Rear Cap) as
    (Len & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len,Loop0.
 split;[exact (eq_trans Len (triple_length _ _ _ _ _))|].
 exists a,dst. split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by (unfold a,deposit,bigToken;lia).
 exact (conj S0a (conj (Eq Sync)
    (conj (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Run Walk)) Loop0))).
Qed.
