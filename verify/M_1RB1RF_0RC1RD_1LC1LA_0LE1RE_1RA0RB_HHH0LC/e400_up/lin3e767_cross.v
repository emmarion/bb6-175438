From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_asc lin3e35_kap lin3e38_sz lin3e40_cross lin3e41_tow lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e665_align lin3e766_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP rowIn.
From L3 Require Import lin3e767_stock lin3e732_parent.
Local Open Scope nat_scope.
Definition labels d r u s n :=
 Z.of_N (6+3*s+n)::List.map (fun i=>KR (dP d)+6-3*valueAt d r u i)%Z (seq 0 (u/2)).
Definition contactData P x G a b :=
 (a<=2*LpN (S P))%N /\ (6<=G)%N /\
 (Z.of_N (bOf (S P) a)+(6*Z.of_N (LpN P)-4-Z.of_N G)=KR P-4*x)%Z /\
 (3*Z.of_N a+Z.of_N b=KR P-3*x)%Z.
Lemma ample P : RegSz P -> (4096<=sixGap P)%N.
Proof.
 intros [H _]. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin P). lia.
Qed.
Theorem to_slot d r u z s n Y :
 let P:=dP d in let h:=u/2 in let G:=(sixGap P-ue (dcl d))%N in
 viable d r -> durable d r u -> (rowPrice d r u<=AP P)%Z ->
 present d r u z -> (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs a b,Crosses P s n Y (passGaps d r u h++[sixGap P]) Bs a b G /\
 List.map Z.of_N (rev Bs)=labels d r u s n /\ contactData P (rowPrice d r u) G a b.
Proof.
 intros P h G V Long Price Pres S0 E.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz. fold P in Sz.
 assert (H:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (proj1 (clock_keep d r u z [] Pres)) as Old.
 pose proof (ample P Sz) as Min.
 pose proof (slot_pass d r u h _ D Old H (all_steps _ _ _ V Long Price) Min) as Cross.
 rewrite <-E in Cross.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (K:1<=P) by (pose proof (proj1 Sz);lia).
 destruct (crossU_last _ P _ _ s n Y Ok Step ltac:(lia) K S0 Cross)
   as (Bs & a & b & HX & Ha & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite E in ERe,EU,EBl.
 destruct (solid_record _ _ _ _ D Old H) as [L T]. fold P h in L,T.
 rewrite L in ERe,EU. rewrite T,map_map,<- (KR_KU P K) in EBl.
 exists Bs,a,b. split;[exact HX|]. split;[exact EBl|].
 split;[exact Ha|]. split;[unfold G;lia|]. split;[|exact EU].
 change (Z.of_N G-Z.of_N (bOf (S P) a)=gz (sixGap P)+4*rowPrice d r u-KR P)%Z in ERe.
 unfold gz,sixGap in ERe. rewrite lin3e0_fastphi.LpF_eq in ERe. lia.
Qed.
