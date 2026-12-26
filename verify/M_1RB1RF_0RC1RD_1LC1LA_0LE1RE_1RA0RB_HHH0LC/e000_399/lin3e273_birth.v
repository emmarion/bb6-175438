From L3 Require lin3e257_budget lin3e258_forecast lin3e261_birth lin3e261_last lin3e261_pay lin3e273_local lin3e273_row lin3e30_carry lin3e34_tr lin3e38_up lin3e40_lvg lin3e41_cyc lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e41_cyc lin3e257_budget lin3e258_forecast lin3e261_last lin3e261_birth lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e40_lvg lin3e273_local lin3e273_row lin3e30_carry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma born_link d e xs G s :
 LvD d -> InvLd d (xs,G,None,None) ->
 joins d e xs G=true -> rsOf s=[] ->
 LKd d [e] (xs,G,None,None) [s].
Proof.
 intros D I0 J H.
 destruct (linkGB_ok (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D (dh e) (dc e) (dlo e) xs G J)
    as [N B].
 exists (linkR (dP d) (dlam d) (dkap d) xs G). split.
 - exact (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ I0 N B).
 - rewrite H. exact I.
Qed.
Lemma new_row e u a :
 LvD e -> seedRoom e u ->
 AscV (dP e) a u [] (Z.to_N a) [lvOf (dP e) (seedRow e u)] /\
 InvLd e (seedRow e u).
Proof.
 intros D [C B].
 exact (lvG_top (dcl e) (dP e) (dh e) (dc e) (dlam e) (dkap e)
   (dlo e) (dM e) (dent e) (dk0 e) (dD0 e) D a u C B).
Qed.
Local Opaque joins lin3e257_gate.outR payment forecast lin3e9_unit.KR.
Theorem birth_action d e r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> birthOK d e r v ->
 acts d [e] r s [] [retained d r rs v;seedRow e (forecast d r v)].
Proof.
 intros s v B (N & S0 & J) (D & C & T) (H & _ & _) F.
 destruct (new_row e _ (payment d r v) (proj1 T) S0) as [U I0].
 assert (Z0:above d r v [] [lvOf (dP e) (seedRow e (forecast d r v))]).
 { unfold above. rewrite <- (proj1 C). exact U. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (Y & Hd & A).
 destruct (penultimate d s r D H F N) as [Ne W].
 split.
 - split;[exact Y|]. split.
   + apply born_link;[exact D|exact Y|exact (joins_last d e _ _ _ Ne W J)|reflexivity].
   + exact (conj I0 (conj I I)).
 - split;[do 2 eexists;exact (conj eq_refl Hd)|exact A].
Qed.
