From L3 Require lin3e15_cross lin3e15_ucls lin3e267_landing lin3e267_law lin3e267_merge lin3e267_small lin3e28_merge lin3e35_kap lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_reg lin3e40_w3 lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e28_merge lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_reg lin3e40_w3 lin3e40_x lin3e40_w4 lin3e41_tow lin3e41_fin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e267_small lin3e267_landing lin3e267_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition descriptor ka i cl h kc jc kk :=
 let P:=PL ka (S (S i)) in let D:=(12*Z.of_nat P+16)%Z in
 mkLd cl P h (residue ka h i) (lamT (S i)) (kapT ka (S i))
   (Z.of_N (RloG cl P)) ((4^Z.of_nat P-D)/4)%Z false h D kc jc kk.
Definition windows ka i cl h :=
 let P:=PL ka (S (S i)) in
 WokG (target ka i) cl P h 3=true /\ mwin false P h h (shortDm ka h i)=true.
Local Opaque PL lin3e9_unit.AP lin3e9_inv.mZ WokG mwin kapT lamT target shortDm cT.
Theorem valid_descriptor ka i cl h a b w :
 3<=ka -> 2*S h<=PbK ka -> h<=PL ka 2 -> ClsD cl -> windows ka i cl h ->
 LvD (descriptor ka i cl h a b w).
Proof.
 intros K J H [C D] [X Y].
 apply (lvg_PL cl ka (S (S i)) h (residue ka h i) (lamT (S i))
   (kapT ka (S i)) false h K (lamT_ge _) C D).
 - rewrite (small_landing ka h i cl K J H). exact X.
 - rewrite (small_merge ka h i K J H). exact Y.
Qed.
Theorem next_descriptor ka i cl h a b w cl' h' a' b' w' :
 3<=ka -> 2*S h'<=PbK ka ->
 ChD (descriptor ka i cl h a b w) (descriptor ka (S i) cl' h' a' b' w').
Proof.
 intros K J. unfold ChD. cbn [descriptor dP dlam dkap dc dh].
 split;[exact (PL_S ka (S (S i)))|].
 split;[exact (lamT_S (S i))|]. split.
 - rewrite <-kapLv_unf. exact (kapT_S ka (S i)).
 - unfold residue. rewrite kapT_S,lamT_S,kapLv_unf.
   exact (hresT ka h' (S i) K J).
Qed.
Definition d5K ka a b w := descriptor ka 2 ucf3A (ka+11) a b w.
Theorem windows5 ka : 3<=ka -> windows ka 2 ucf3A (ka+11).
Proof.
 intro K. split;[|exact (mwin5_K ka K)].
 rewrite <-(small_landing ka (ka+11) 2 ucf3A K (bound5 ka K)
    ltac:(pose proof (P3_ka ka K);lia)).
 exact (wokG5_K ka K).
Qed.
Theorem fifth_ok ka a b w : 3<=ka -> LvD (d5K ka a b w).
Proof.
 intro K. apply valid_descriptor;[exact K|exact (bound5 ka K)|pose proof (P3_ka ka K);lia
   |exact (clsX_D _ (or_intror (or_introl eq_refl)))|exact (windows5 ka K)].
Qed.
Theorem ch45_K ka a b w a' b' w' :
 3<=ka -> ChD (d4K ka a b w) (d5K ka a' b' w').
Proof.
 intro K. exact (next_descriptor ka 1 ucb3 (ka+9) a b w ucf3A (ka+11) a' b' w' K (bound5 ka K)).
Qed.
Theorem tow45_K ka a b w a' b' w' :
 3<=ka -> TowD [d4K ka a b w; d5K ka a' b' w'].
Proof.
 intro K. split;[exact (lvg4_K ka K)|]. split;[apply ch45_K;exact K|].
 split;[apply fifth_ok;exact K|split;exact I].
Qed.
