From BusyCoq Require TM.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e91_chain lin3e221_loop lin3e540_touch lin3i14_e540_touch lin3e549_bounds lin3e550_first lin3e572_depth lin3e572_real lin3e577_embed lin3e583_link lin3i14_e595_depth lin3e596_link lin3e596_reserve lin3e597_link lin3e597_cut lin3e584_plan lin3i14_e597_frame lin3e597_height lin3e599_lift lin3e599_top lin3i14_e559_entry lin3i14_e595_route lin3e595_calls lin3e583_frame lin3e572_frame lin3e582_flow lin3e223_place lin3e599_pending.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem pending_entry n I src :
 let k:=level n in fullEntry n I src ->
 exists j x,atHandoff n I src j /\ firstPrice k x /\
   pendingReturn (secondData k x) (firstSeed k j) askDate
     (contactHeight k) (altitude k 1).
Proof.
 intros k (N & _ & A & H). assert (K:7<=k) by (unfold k,level;lia).
 destruct (regular_depth n I src K A) as (j & x & J & X & R & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (proj2 (reserve_prices k)) as V. fold k in H.
 pose proof (prior_link _ _ _ (include_link _ _ _ (regular_link k x I ltac:(lia) X ltac:(lia)))) as L.
 pose proof (prior_link _ _ _ (regular_third_link k x y I K X Y H)) as M.
 destruct (pending_lift _ _ _ _ L R) as (u & U & F).
 destruct (pending_lift _ _ _ _ M U) as (v & D & G).
 exists j,x. split;[exact J|]. split;[exact X|].
 exact (F _ _ _ (G _ _ _ (top_pending k x y I v K X Y D))).
Qed.
Definition waiting n I src q p e :=
 let k:=level n in
 exists z w c,src -[tm]->+ c /\ stage n (Fb1R (S n)) I q true p z c /\
   routeAt (upperP k) (atDate k q) true p z false e w.
Theorem root_pending n I src j x h p e :
 let k:=level n in 7<=k -> firstPrice k x -> atHandoff n I src j ->
 pendingReturn (secondData k x) (firstSeed k j) h p e ->
 p+3<=I -> waiting n I src (callDate h) p e.
Proof.
 intros k K X T (L & z & w & A & V) C. change (h<x) in L.
 destruct (regular_route n I src j x h true p z K X T ltac:(lia) C
    (route_second_path _ _ _ _ _ _ _ A)) as (a & c & B & E & P & S0).
 change (List.tl a=z) in E. cbv beta iota zeta delta [desc base secondData] in V.
 rewrite input_second,size_second,<-E in V.
 destruct (regular_accept _ _ _ _ _ _ _ _ K B
   (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) V) as (u & Y & _).
 exists a,u,c. exact (conj P (conj S0 Y)).
Qed.
