From L3 Require Import c6_to_z09_h2 e108_to_xv8_fall e134_to_i06_rear e137_to_e293_walk e21_to_e196_balance e227_to_e373_lift e35_to_e702_origin
 e37_to_e127_toti e478_to_e478_gen e478_to_f03_fits e83_to_e105_model e89_to_e493_accept e89_to_e701_range e94_to_e134_era e9_to_e16_pi.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e108_l1s lin3e705_trail lin3e705_end lin3h94_tail lin3e134_tok lin3e134_pat lin3e478_seed.
Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast
 lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3f01_tight lin3h94_tail lin3e134_tok lin3e134_pat lin3e108_l1b lin3e134_end lin3e478_ratio
 lin3e478_gen lin3e478_seed lin3e478_moves.
From Coq Require Import Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Definition exactRoom k i t (g:N) :=
 (4*((tokJ k (i+2) (t+2)-14)/3)+12<=Z.of_N g)%Z.
Theorem exact_ready ka y b k i n g :
 3<=ka -> 1<=b<8 -> bracket (cqK ka) (start_at ka y) b ->
 firstCount ka y b k+1<=n -> firstRoom ka y b k n \/ exactRoom ka i n g ->
 (start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N [R|R] X E G;[exact (tight_ready ka y b k i n g K B H N R X E G)|].
 destruct (plan_read ka y b k i K B H X ltac:(unfold expOK in *; lia)) as (tl & P & Read).
 rewrite P. apply (head_ok ka K); [exact Read|lia|exact E|exact G|].
 destruct (Nat.lt_ge_cases (S (firstCount ka y b k)) n) as [L|L]; [left;exact L|].
 right. destruct (firstTag ka y b k); [right|exact I].
 replace (firstCount ka y b k+3) with (n+2) by lia. exact R.
Qed.
(* the first turn of the tail has room: its plan leaves two counts free, or the gap g pays the exact token *)
Definition tailRoom o n h i t g := headFitsO o n h t \/ exactRoom (level n) i t g.
Theorem cross_core o n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> tailRoom o n h i t g ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 unfold tailRoom,headFitsO in Fits. fold k in Fits. set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|]. replace (S v-1) with v in Fits by (clear;lia).
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (exact_ready k _ _ v i t g K B D J Fits H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by (clear - A L N m;lia).
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 pose proof (plan_length k (tailOffsetO o m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffsetO o m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAtO. fold m k i.
 replace (turnsLeftO o m h) with (S v) by (clear - A UU m;lia). replace (S v-1) with v by lia.
 exact End.
Qed.
