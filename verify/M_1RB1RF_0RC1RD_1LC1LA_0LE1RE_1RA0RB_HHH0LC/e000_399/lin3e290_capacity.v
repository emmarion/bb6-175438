From L3 Require lin3e227_relay lin3e228_capacity lin3e228_loop lin3e255_run lin3e255_tick lin3e257_exit lin3e257_gate lin3e257_measured lin3e259_block lin3e259_index lin3e263_age lin3e27_geo lin3e285_index lin3e287_level lin3e290_peak lin3e38_up lin3e41_inv lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_inv lin3e38_up lin3e255_tick lin3e257_exit lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_block lin3e228_capacity lin3e228_loop lin3e227_relay lin3e255_run lin3e257_measured lin3e285_index lin3e257_gate lin3e287_level lin3e27_geo lin3e290_peak.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma floor_bound d r n :
 LvD d -> roomR d r n -> outR d r n<=dM d.
Proof.
 intros D U. pose proof (proj1 (proj2 D)) as L.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (P:0<l^Z.of_nat n) by (apply Z.pow_pos_nonneg;lia).
 assert (V:muL l^Z.of_nat n*vL l k r/l^Z.of_nat n<=vL l k (dM d)).
 { apply Z.div_le_upper_bound;[exact P|]. exact U. }
 unfold outR,exitR. fold l k. apply Z.div_le_upper_bound;[lia|].
 unfold vL at 2 in V. clear - V. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque lin3e224_class.balanced lin3e35_kap.PK lin3e38_k2.kap2K lin3e38_fin.M2K lin3e92_inv.remT vL muL lam2.
Theorem bottom_bound ka v A Q b q look :
 3<=ka -> 2<=A -> 2<=look -> markerAt A (Q+(q-1))<=17*look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q.
Proof.
 intros K B L M W H. set (i:=q-1) in *.
 pose proof (root_ok ka (ka+5) (ka+6) v K) as D.
 rewrite <-(initial_feed ka v A Q look q K B W i ltac:(unfold i;lia)).
 unfold feed. apply floor_bound;[exact D|].
 pose proof (window_tail _ _ _ _ _ W L) as T.
 replace (indexAt A Q+8*i) with (indexAt A (Q+i)) in T by (unfold indexAt,pairsAt;lia).
 replace (waitingAt A Q+2*i) with (waitingAt A (Q+i)) in T by (unfold waitingAt;lia).
 set (n:=markerAt A (Q+i)) in *.
 pose proof (capacity_guard ka (indexAt A (Q+i)) (waitingAt A (Q+i)) look
   (repeat 0%Z n) K ltac:(rewrite repeat_length;exact M) (window_checks _ _ _ _ K T)) as Cap.
 unfold capSb in Cap. rewrite repeat_length in Cap. apply Z.leb_le in Cap.
 unfold roomR,currentR,balanceAt. cbn [lowD root d2T dlam dkap dM countAt]. exact Cap.
Qed.
