From L3 Require lin3e221_loop lin3e223_place lin3e228_loop lin3e255_tick lin3e257_measured lin3e259_index lin3e263_age lin3e27_geo lin3e283_age lin3e283_scheme lin3e287_orbit lin3e302_pure lin3e313_peel lin3e320_input lin3e320_product lin3e374_dates lin3e38_k2 lin3e390_span lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e41_tow lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e283_scheme lin3e228_loop lin3e257_measured lin3e259_index lin3e263_age lin3e390_span lin3e374_dates lin3e313_peel lin3e255_tick lin3e302_pure lin3e320_input lin3e320_product lin3e287_orbit lin3e27_geo lin3e38_k2.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt vL remB next_cash lin3e257_gate.scaleR.
Lemma same_column ka irr A z Q q v j :
 let d:=lowD ka v in let F:=feedB ka irr A Q in
 3<=ka -> 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) (q+3+j) ->
 clockAt (Q+q)=0 -> clockAt (Q+(q+3))=3 ->
 countAt (source z) (Q+(q+3))=countAt (source z) (Q+q)+2 ->
 next_cash d z (Q+(q+3)) (F (q+3))=next_cash d z (Q+q) (F q).
Proof.
 intros d F K B W C X Y.
 pose proof (root_ok ka (ka+7) (ka+8) v K) as L.
 refine (same_input d z _ _ _ _ C X Y L _).
 pose proof (origin_feed ka irr A Q (q+4) v j K B
    ltac:(replace (q+4-1+j) with (q+3+j) by lia;exact W)) as H.
 unfold F,d. rewrite H by lia. rewrite (H q) by lia.
 replace (q+3) with (S (S (S q))) by lia. rewrite !affine_next_i by exact L. reflexivity.
Qed.
Local Open Scope Z_scope.
Local Opaque lam2 muL lin3e39_inst.lamT lin3e39_inst.kapT upperP factor lamNext.
Theorem input_product n irr l Rt v f tail A z Q top c :
 let d:=lowD (level n) v in let ds:=d::f::tail in
 let r:=remB (level n) irr A Q in let t:=countAt (source z) Q in
 TowD ds -> DatedBoth n irr l Rt ds A z Q top c -> clockAt Q=O ->
 (lamNext lam2*lam2^Z.of_nat t)*vL (dlam f) (dkap f) (next_cash d z Q r)=
 factor (upperP (level n)) lam2*muL lam2^Z.of_nat (t-1)*vL lam2 (kap2K (level n)) r.
Proof.
 intros d ds r t D [X T] C. fold r in X,T.
 destruct (rows_at ds z Q r top) as [|s u];[exact (False_rect _ (proj1 (proj2 T)))|].
 exact (zero_product d f tail s u z Q r top D (hres2_K (level n) ltac:(unfold level;lia))
  (proj1 T) (proj2 (proj1 (proj2 T))) X C).
Qed.
