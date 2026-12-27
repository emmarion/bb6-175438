From L3 Require Import e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e239_to_e506_start e246_to_h81_walk
 e252_to_e391_range e33_to_e115_p10 e491_to_e706_join e702_to_xs8_enter e703_balance_to_balance e74_to_e196_spill e89_to_e701_range.
From BusyCoq Require TM.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e368_origin lin3e36_res lin3e93_sweep.
Import lin3e223_place lin3e526_path lin3e672_lean lin3e673_left lin3e540_touch lin3e502_date lin3e703_shift lin3e700_space lin3e96_ind lin3e221_blocks
 lin3e368_origin lin3e137_cnt lin3e36_res lin3e92_inv lin3e703_balance lin3e704_size lin3e704_hidden lin3e705_gate lin3e37_lean lin3e710_exact
 lin3x07_fcap lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Theorem walk_lift_gap n Fb q R z c T post :
 let k:=level n in
 partialSpace n q -> mergeLift k (20+8*(q+2)) (3+2*(q+2)) ->
 upperArrival n Fb (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (3*p4 (upperP k)<=Z.of_N g+2 /\ 15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\ readyWith n Fb q g (runsZ (upperP k) post T) dst.
Proof.
 intros k (L & Count & F) ((A & B & C & D & _) & V & _) (Gt & _ & s & x & Y & P & J & _ & U & ->) W g.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (base_data _ _ _ _ _ K Gt P) as (Pay & Z & _).
 change (15*(Z.of_N (bigToken s x)-6)=tokenPrice k q)%Z in Z.
 assert (M:(2<=bigToken s x)%N) by (unfold bigToken;lia).
 assert (Exact:g=(bigToken s x-2)%N).
 { unfold g,externalGap. apply N2Z.inj. rewrite Z2N.id by lia. lia. }
 rewrite Exact. split;[exact (big_gap k _ Pay)|].
 split;[split;lia|].
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in U;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n Fb (S q))) as (Bs & b & R0 & Run & Ge & B2 & Gap).
 eexists. split;[exact Run|].
 unfold readyWith,tailBase,tailPairs,tailWait. fold k.
 set (h:=18+4*q) in *. set (a:=pairBase k false h+10) in *.
 set (i:=20+8*(q+2)+6) in *. set (t:=S (S (3+2*(q+2)))) in *.
 assert (E:i0K k+(a-2)=i).
 { unfold a,pairBase,firstIndex,origin,h,i,i0K. fold k in L. apply correct_date in L.
   pose proof (Nat.Div0.mul_div_le k 2). lia. }
 assert (V1:valOKh k i (t+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down k i t (t+1) K D ltac:(unfold t;lia))) as Cap.
 pose proof (hidden_trail k a a t (bigToken s x-2)%N (runsZ (upperP k) post T)
    (restAt k false (cntA (S n) false) (18+4*S q) (Lres (S n) Fb)) Bs b R0
    K F ltac:(unfold a;lia) ltac:(unfold t;lia)) as End.
 cbv zeta in End. rewrite E in End. specialize (End V1 Cap Ge B2 Gap).
 unfold freeLeft. fold k. fold k in L. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r q))).
 replace (20+8*S q+8+6) with i by (unfold i;lia).
 replace (S (S (S (S (3+2*S q))))) with t by (unfold t;lia).
 exact End.
Qed.
