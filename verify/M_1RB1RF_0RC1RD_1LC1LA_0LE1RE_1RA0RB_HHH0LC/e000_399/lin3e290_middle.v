From L3 Require lin3e228_free lin3e228_loop lin3e236_fresh lin3e238_range lin3e243_affine lin3e243_tiny lin3e257_budget lin3e257_measured lin3e258_forecast lin3e259_block lin3e259_index lin3e259_shape lin3e263_age lin3e263_scheme lin3e290_advance lin3e290_capacity lin3e290_peak lin3e290_scale lin3e38_up lin3e39_inst lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_shape lin3e263_scheme lin3e259_block lin3e228_loop lin3e257_measured lin3e290_peak lin3e290_capacity lin3e243_affine lin3e236_fresh lin3e238_range lin3e290_advance lin3e243_tiny lin3e290_scale lin3e39_inst lin3e228_free.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition headroom A Q q look :=
 markerAt A (Q+(q-1))<=17*look /\
 (0<q/4 -> 240+100*(markerAt (A/4) (Q/4+(q/4-1))+(q/4-1))+markerAt A Q<=17*(q-1+look)).
Local Opaque lin3e227_relay.balanceAt lin3e34_tr.InvL lin3e27_geo.lam2 lin3e38_k2.kap2K lin3e27_geo.lamNext lin3e39_link.kapN lin3e20_zone.Pnx lin3e35_kap.PK lin3e27_geo.vL lin3e223_place.upperP lin3e39_link.phiG lin3e39_link.Sh0G.
Lemma middle_bound ka v x j w A Q b q look s u :
 let d:=lowD ka v in let f:=d3K ka x j w in
 3<=ka -> InvLd d s -> Firstd d (currentR ka A Q) (rsOf s) -> betweenD d f s u ->
 dated (established A 1 b) Q (brief s) -> clockAt Q=0 ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 headroom A Q q look ->
 fits_at f (established (A/4) 0 b) (Q/4) u (q/4).
Proof.
 intros d f K H R B [_ [C M]] Z0 W [_ L] P.
 rewrite brief_phase,Z0 in C. rewrite marker_brief in M.
 destruct s as [[[rs G] [g|]] [gf|]];try discriminate.
 destruct (zero_link _ _ _ _ _ B) as [Ne Link].
 assert (Al:Aligned ka (indexAt A Q) (waitingAt A Q) (freshL rs (N.to_nat G+2))).
 { unfold freshL. replace (N.of_nat (N.to_nat G+2-2)) with G by lia. exact (conj H R). }
 change (length rs=markerAt A Q) in M.
 specialize (L P). rewrite <-M in L.
 pose proof (scaled_tiny _ _ _ _ _ _ _ K Ne Al W L) as Tiny.
 pose proof (proj2 (proj1 (third_range ka _ K Tiny))) as T.
 rewrite budget_shift in T by exact K.
 rewrite (next_counter ka v f rs G u Link) in T.
 apply floor_bound;[exact (proj1 (tow3_K ka x j w K))|].
 apply middle_room;[exact K| |exact T].
 rewrite lam3_eq,kap3K_eq,kapLv_unf. exact (proj2 (proj2 (proj2 (proj2 Link)))).
Qed.
