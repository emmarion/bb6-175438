From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e27_geo lin3e27_inv lin3e20_zone lin3e30_carry lin3e40_cross lin3e257_gate lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e227_upper lin3e257_measured lin3e18_geo lin3e323_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fresh_exit d xs r :
 let P:=dP d in
 LvD d -> valid_writes d xs -> Firstd d r xs ->
 (forall x,dlo d<=x<=AP P -> 4100<=KR P+4-3*x) ->
 rAt (KR P) r (map gz (gapsOf P xs))=outR d r (length xs).
Proof.
 intros P D (_ & A & G & _) (_ & _ & H) Gap.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match xs with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct xs;[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ (KR P) _ r G B)) as T.
 rewrite <-trR_last,(gzL_gapsOf P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (AP P) Gap xs A).
 assert (E:length (trR (KR P) r (map (gOut (KR P)) xs))=S (length xs))
   by (rewrite trR_length,map_length;reflexivity).
 destruct (trR_hd (KR P) (map (gOut (KR P)) xs) r) as [tl X].
 rewrite X in E,T |- *. injection E as E. rewrite <-E. exact (exit_value _ _ _ _ L T).
Qed.
Definition bare P xs : list lev := [(gapsOf P xs,None,None)].
Definition paid_zone d r xs : list lev :=
 let P:=dP d in
 [(gapsOf P (fresh_prefix d r xs)++[(6*lin3e0_fastphi.LpF P)%N],
   Some (Z.to_N (outR d r (length xs)-tollL P)),None)].
Theorem bottom_place ka v xs r :
 let d:=lowD ka v in let P:=dP d in
 (3<=ka)%nat -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) -> tollL P<=outR d r (length xs) ->
 valid_writes d (fresh_prefix d r xs) /\ length (fresh_prefix d r xs)=length xs /\
 Firstd d (scaleR d r) (fresh_prefix d r xs) /\
 forall X, AscV P X r (bare P xs) (Z.to_N X) (paid_zone d r xs).
Proof.
 intros d P K U F Fit Pay.
 destruct (bottom_ledger ka v K) as (D & C & A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (Y & Valid & Len & _).
 refine (conj Valid (conj Len (conj (next_first _ _ _ D C U F) _))).
 intro X. pose proof (fresh_exit d xs r D U F Gap) as O.
 destruct D as (B & _ & (Ok & Run & H) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (P0:(1<=P)%nat) by exact (Nat.le_trans 1 2 P (le_S _ _ (le_n _)) B).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) P0 Y) as V.
 cbv zeta in V. fold P in O. rewrite O,<- (KR_KU _ P0) in V. unfold tollL in Pay.
 fold d P in Pos. exact (V ltac:(lia) ltac:(lia)).
Qed.
