From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_cert lin3e20_zone lin3e27_law lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e525_pass lin3e525_raw lin3e41_tow lin3e41_cyc lin3e257_div lin3e257_gate lin3e227_upper lin3e230_cost lin3e30_e2c lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lastPaid P r rs := last (newL P r rs) 0.
Definition budgeted d r rs :=
 LvD d /\ (4<=dP d)%nat /\
 tested (dcl d) (dP d) (dlo d) (dM d) r rs.
Definition sixGap P := (6*lin3e0_fastphi.LpF P)%N.
Definition readyGap d s := lin3e34_tr.GI (dP d) (dM d) s.
Definition further P x g gf := thirdGap P gf-bill P x g/15.
Definition afterCarry P r rs g : lst :=
 (removelast (newL P r rs),(Z.to_N (token P (lastPaid P r rs) g)-2)%N,None,None).
Inductive Rise : nat -> Z -> list lev -> list lev -> Prop :=
| RiseTop P r :
   (1<=P)%nat -> 0<=r -> 0<=r-tollL P ->
   Rise P r [] [([sixGap P],Some (Z.to_N (r-tollL P)),None)]
| RisePlace d r rs G b z :
   budgeted d r rs -> readyGap d (rs,G,None,b) ->
   Rise (dP d) r (lvOf (dP d) (rs,G,None,b)::z)
     (lvOf (dP d) (plS (dP d) r rs G b)::z)
| RiseMerge d r rs g z :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,None) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,None)::z)
     (lvOf (dP d) (mgS (dP d) r rs g)::z)
| RiseCarry d r rs g gf z z' :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   enough d (lastPaid (dP d) r rs) g gf ->
   Rise (Pnx (dP d)) (further (dP d) (lastPaid (dP d) r rs) g gf) z z' ->
   Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)::z)
     (lvOf (dP d) (afterCarry (dP d) r rs g)::z').
Theorem rise_sound P r z z' : Rise P r z z' ->
 forall X, AscV P X r z (Z.to_N X) z'.
Proof.
 intro T. induction T as [P r H R U|d r rs G b z [D [K L]] B|
    d r rs g z [D [K L]] B F|d r rs g gf z z' [D [K L]] B F J T IH];intro X.
 - exact (ascV_nil P X r H U R).
 - exact (proj1 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs G b z B L)).
 - exact (proj1 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g z B L F)).
 - set (P:=dP d) in *. set (u:=lastPaid P r rs) in *.
   destruct J as ((Y & W & C) & A & E & R).
   assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
   assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
   destruct (exact_fees P u g) as (X1 & X2).
   assert (J:B0of P (dM d)<=Z.of_N (Z.to_N (token P u g)-2)).
   { change (B0of P (dM d)<=token P u g-2) in R. clear - R. lia. }
   exact (proj1 (var_carry (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g gf z
      (dkc d) (djc d) (dkk d) (Z.to_N (token P u g)) z' B L T0
      F Y W C A H0 _ _ X1 X2 (IH (token P u g)) J)).
Qed.
