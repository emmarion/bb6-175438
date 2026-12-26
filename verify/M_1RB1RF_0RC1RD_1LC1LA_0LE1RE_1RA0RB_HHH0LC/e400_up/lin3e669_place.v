From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e661_place lin3e664_solid lin3e9_inv.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma install_any d r u h :
 let P:=dP d in
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u h ->
 (tollL P<=valueAt d r u h)%Z ->
 goesUp P (rowIn d r u) [(passGaps d r u h,None,None)] [installed d r u h].
Proof.
 intros P D R H Steps Pay X.
 pose proof (solid_pass d r u h D R H Steps) as Cross.
 destruct (solid_record d r u h D R H) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
