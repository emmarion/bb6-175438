From L3 Require lin3e227_upper lin3e236_fresh lin3e237_affine lin3e243_place lin3e244_cap lin3e255_tick lin3e27_geo lin3e38_up lin3e39_inst lin3e41_cyc lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e41_tow lin3e41_fin lin3e39_inst lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e38_up lin3e237_affine lin3e243_place lin3e244_cap lin3e41_cyc.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition specs ka w := [root ka (ka+5) (ka+6) w;d3K ka 0 0 0].
Lemma specs_ok ka w : (3<=ka)%nat -> TowD (specs ka w).
Proof.
 intro K. split;[exact (root_ok _ _ _ _ K)|].
 split;[exact (ch23_K ka _ _ _ _ _ _ K)|exact (tow3_K ka _ _ _ K)].
Qed.
Local Opaque kapT lamT lin3e20_zone.Pnx lin3e35_kap.PK lin3e34_tr.InvL vL lin3e39_link.kapN lamNext lam2 lin3e38_k2.kap2K lin3e39_link.phiG lin3e39_link.Sh0G.
Lemma ready_link ka w rs y r st :
 rs<>[] -> UpInv ka (freshL rs y) -> pre3 ka st ->
 synced ka (last rs 0) (Z.of_nat (y-2)) ->
 15*r=signed3 ka (last rs 0) (Z.of_nat (y-2)) ->
 aligned3 ka r st ->
 0<=vL lam3 (kap3K ka) r ->
 TInv (specs ka w) [freshL rs y;st].
Proof.
 intros Ne U V Sync E (_ & C & B & H) F.
 split;[exact U|]. split.
 2:{ split.
     - exact V.
     - split;exact I. }
 rewrite lam3_eq,kap3K_eq,kapLv_unf in H,F.
 exists r. split.
 2:{ destruct (rsOf st);[exact I|exact H]. }
 refine (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ U Ne _).
 replace (Z.of_nat (y-2)) with (Z.of_N (N.of_nat (y-2))) in Sync,E by lia.
 split;[exact Sync|]. split;[exact E|]. split;[exact C|]. split;[exact B|exact F].
Qed.
