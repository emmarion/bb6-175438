From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e11_inv lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e41_cyc lin3e8_arith lin3e34_tr lin3e38_up lin3e227_upper lin3e257_exit lin3e257_div lin3e257_gate lin3e9_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition fields := (nat*N*option N*option N)%type.
Definition brief (s:lst) : fields :=
 let '(rs,G,a,b):=s in (length rs,G,a,b).
Definition localNext d r (v:fields) : fields :=
 let '(n,G,a,b):=v in let P:=dP d in let x:=outR d r n in
 match a,b with
 | None,_ => (S n,(6*lin3e0_fastphi.LpF P)%N,
    Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g,None =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (n,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)
                -Z.of_nat (lin3m2_ahalf.cOv q))))
 | Some g,Some _ => (n,(Z.to_N (token P x g)-2)%N,None,None)
 end.
Definition localOK d r (v:fields) :=
 let '(n,G,a,b):=v in let x:=outR d r n in
 x<=dM d /\ match a,b with
 | Some g,Some gf=>enough d x g gf
 | _,_=>True end.
Definition betweenD d e :=
 LinkD (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
        (dh e) (dc e) (dlo e).
Definition initialD d e s z u :=
 betweenD d e s u /\ match rsOf z with []=>True|x::_=>u=scaleR e x end.
Definition slot d r (s:lst) :=
 let '(rs,G,a,b):=s in let P:=dP d in
 match a with
 | None=>plS P r rs G b
 | Some g=>mgS P r rs g
 end.
Lemma slot_tick d ds s t r :
 hasSpace s -> roomR d r (length (rsOf s)) ->
 tick (d::ds) r (s::t) (slot d r s::t).
Proof.
 intros H F. apply Z.leb_le in F.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb (dlam d) (dkap d) (dM d) r rs=true) in F;
   unfold tick;cbn [upT];unfold upSd,upSP,upSF;rewrite F;reflexivity.
Qed.
Lemma slot_next d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> hasSpace s ->
 brief (slot d r s)=localNext d r (brief s).
Proof.
 intros D I F H. pose proof (scalar_exit _ _ _ D I F) as E.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (last (newL (dP d) r rs) 0=outR d r (length rs)) in E;
   cbn [slot plS mgS brief localNext];rewrite E;unfold newL;
   rewrite ?removelast_length,trR_length,map_length;reflexivity.
Qed.
