From L3 Require lin3e257_div lin3e259_origin lin3e261_last lin3e27_geo lin3e39_inst lin3e39_link lin3e41_cyc lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e41_tow lin3e27_geo lin3e39_link lin3e41_cyc.
Import ListNotations.
From L3 Require Import lin3e261_last lin3e257_div lin3e259_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma phi_mod l k K U A O P E V D F T W R x :
 (exists b, D=15*b) ->
 (15 | phiG l k K U A O P E V D F T W R x).
Proof.
 intros (b & ->). unfold phiG,EBG,Psi15G.
 match goal with |- (15 | 15 * ?y - (15*b-30*F*?a-15*T+15*W)) =>
    exists (y-b+2*F*a+T-W); ring end.
Qed.
Theorem link_exact d x G :
 (15*Z.of_N G+linkPhi d x) mod 15=0.
Proof.
 unfold linkPhi. cbv zeta.
 destruct (divisors (dP d)) as (b & _ & B & _).
 rewrite Z.mod_divide by lia. apply Z.divide_add_r.
 - exists (Z.of_N G). ring.
 - apply phi_mod. exists b. exact B.
Qed.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi kapN lamNext phiG EXG vL.
Lemma joins_ok d e x G v :
 dlam e=lamNext (dlam d) -> dkap e=kapNL (dlam d) (dkap d) (dP d) ->
 lamNext (dlam d)*15*(Z.of_N G-4)=
   (income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+lamNext (dlam d)*income d 0 ->
 (15*Z.of_N G+linkPhi d x)/15=v ->
 Firstd e v [] ->
 joins d e [x] G=true.
Proof.
 intros L K S0a E (C & B & V). rewrite L,K in V.
 unfold joins,linkGB. cbn [last].
 apply (proj2 (Bool.andb_true_iff _ _)). split.
 2:{ apply Z.leb_le. rewrite <-E in V. exact V. }
 apply (proj2 (Bool.andb_true_iff _ _)). split.
 2:{ apply Z.leb_le. rewrite <-E in B. exact B. }
 apply (proj2 (Bool.andb_true_iff _ _)). split.
 2:{ apply Z.eqb_eq. rewrite <-E in C. exact C. }
 apply (proj2 (Bool.andb_true_iff _ _)). split;apply Z.eqb_eq;[exact S0a|exact (link_exact d x G)].
Qed.
