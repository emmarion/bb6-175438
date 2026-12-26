From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e544_head lin3e653_find lin3e659_bound lin3e316_wide lin3e38_sz lin3e577_tick lin3e40_cross lin3e227_upper lin3e661_place lin3e664_solid lin3e567_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition viable d r :=
 LvD d /\ RegSz (dP d) /\ (0<=capital d r /\ dlo d<=r)%Z.
Lemma usable d r u :
 let h:=wideMarker d r u in
 viable d r -> h<=u/2 /\ intact d r (S u) h /\
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
Proof.
 intros h (D & A & B & R).
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 fold (wideMarker d r u) in J,G. fold h in J,G.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (mark_order d r 0 0 u i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ R V). }
 split;[exact J|]. split;[|exact Offer].
 unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (proj2 (proj2 (wide_bounds _ A))).
 pose proof (Offer i ltac:(lia)) as L. unfold valueAt in L. lia.
Qed.
Definition permit d r u :=
 forall i,i<wideMarker d r u -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Theorem place_again d r u m :
 let h:=wideMarker d r u in let P:=dP d in
 viable d r -> permit d r u -> intact d r u m -> h<=m ->
 (tollL P<=valueAt d r u h)%Z ->
 intact d r (S u) h /\
 goesUp P (rowIn d r u) [(firstn h (passGaps d r u m),None,None)] [installed d r u h].
Proof.
 intros h P V Test Old B Pay.
 destruct (usable _ _ u V) as (J & New & L). fold h in J,New,L.
 split;[exact New|]. destruct (take_intact _ _ _ _ _ B Old) as [R E].
 rewrite E. intro X. pose proof (Nat.Div0.mul_div_le u 2).
 destruct V as (D & A & _).
 assert (Steps:paidSteps d r u h).
 { intros i I. split;[|exact (Test _ I)].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i I))). }
 pose proof (solid_pass d r u h D R ltac:(lia) Steps) as Cross.
 destruct (solid_record d r u h D R ltac:(lia)) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
